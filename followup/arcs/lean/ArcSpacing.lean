import ArcNumeric
import Mathlib.Data.Finset.Max

/-! One- and two-fold discrete moment inequalities. -/
noncomputable section
open Finset
namespace ArcLift

variable {I : Type} [LinearOrder I] {S : Finset I} {z : I → ℝ}

def Spaced (S : Finset I) (z : I → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → z x+1 ≤ z y

lemma Spaced.subset {U : Finset I} (h : Spaced S z) (sub : U ⊆ S) :
    Spaced U z :=
  fun x hx y hy => h x (sub hx) y (sub hy)

lemma spread (h : Spaced S z) (l r : ℝ) (b : ∀ i ∈ S, l ≤ z i ∧ z i ≤ r)
    (hne : S.Nonempty) : (S.card : ℝ) ≤ r-l+1 := by
  induction S using Finset.induction_on_max generalizing r with
  | h0 => simp at hne
  | step x T lt ih =>
    have hx : x ∉ T := fun e => lt_irrefl _ (lt x e)
    have hl := b x (mem_insert_self x T)
    rw [card_insert_of_not_mem hx,Nat.cast_add,Nat.cast_one]
    rcases T.eq_empty_or_nonempty with e|ne
    · rw [e,card_empty,Nat.cast_zero]
      linarith
    · have ht := h.subset (subset_insert x T)
      have bb : ∀ i ∈ T, l ≤ z i ∧ z i ≤ r-1 := by
        intro i hi
        have hm : i ∈ insert x T := mem_insert.mpr (Or.inr hi)
        exact ⟨(b i hm).1,by linarith [h i hm x (mem_insert_self x T) (lt i hi)]⟩
      linarith [ih ht (r-1) bb ne]

lemma moment_one (h : Spaced S z) :
    (S.card : ℝ)^3 - S.card ≤ 12*∑ i ∈ S, (z i)^2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp
    by_cases one : S.card = 1
    · have hn : 0 ≤ ∑ i ∈ S, (z i)^2 := sum_nonneg (fun i _ => sq_nonneg _)
      rw [one,Nat.cast_one]
      linarith
    let a := S.min' ne
    let b := S.max' ne
    have ha : a ∈ S := S.min'_mem ne
    have hb : b ∈ S := S.max'_mem ne
    have ab : a ≠ b := by
      intro e
      apply one
      apply card_eq_one.mpr
      refine ⟨a,?_⟩
      ext i
      rw [mem_singleton]
      constructor
      · intro hi
        exact le_antisymm ((S.le_max' i hi).trans e.ge) (S.min'_le i hi)
      · exact fun hi => hi.symm ▸ ha
    have bt : b ∈ S.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
    have sub := ssubset_trans (erase_ssubset bt) (erase_ssubset ha)
    have bound := ih _ sub (h.subset (Finset.ssubset_def.mp sub).1)
    have span := spread h (z a) (z b) (by
      intro i hi
      constructor
      · rcases (show a ≤ i from S.min'_le i hi).eq_or_lt with rfl|lt
        · exact le_rfl
        · linarith [h a ha i hi lt]
      · rcases (show i ≤ b from S.le_max' i hi).eq_or_lt with rfl|lt
        · exact le_rfl
        · linarith [h i hi b hb lt]) ne
    have pos : (1:ℝ) ≤ S.card := by exact_mod_cast (card_pos.mpr ne : 0 < S.card)
    have sq : ((S.card:ℝ)-1)^2 ≤ (z b-z a)^2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have count : (S.card:ℝ) = (((S.erase a).erase b).card:ℝ)+1+1 := by
      exact_mod_cast show S.card = ((S.erase a).erase b).card+1+1 by
        rw [card_erase_add_one bt,card_erase_add_one ha]
    rw [count,← sum_erase_add S (fun i => (z i)^2) ha,
         ← sum_erase_add (S.erase a) (fun i => (z i)^2) bt]
    rw [count] at sq
    linarith only [sq,sq_nonneg (z a+z b),bound]

variable {α : Type}

/-- An arbitrary list mapped to levels with capacity two. -/
theorem moment_two (U : Finset α) (f : α → I)
    (h : Spaced (U.image f) z)
    (cap : ∀ t, (U.filter fun i => f i = t).card ≤ 2) :
    (U.card:ℝ)^3 ≤ 48*(∑ i ∈ U, (z (f i))^2) + 4*U.card := by
  let V := U.image f
  let n := fun t => (U.filter fun i => f i = t).card
  let big := fun t => n t = 2
  let W := V.filter big
  have sub : W ⊆ V := filter_subset _ _
  have split (φ : I → ℝ) :
      ∑ i ∈ U, φ (f i) = (∑ t ∈ V, φ t) + ∑ t ∈ W, φ t := by
    have maps : ∀ i ∈ U, f i ∈ V := fun i hi => mem_image_of_mem f hi
    rw [← sum_fiberwise_of_maps_to maps (fun i => φ (f i))]
    dsimp only [W]
    rw [sum_filter,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro t ht
    obtain ⟨a,ha,e⟩ := mem_image.mp ht
    have small : 0 < n t := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,e⟩⟩
    have eq : ∑ i ∈ U.filter (fun i => f i = t), φ (f i) =
        ∑ _i ∈ U.filter (fun i => f i = t), φ t :=
      sum_congr rfl fun i hi => congrArg φ (mem_filter.mp hi).2
    have large : n t ≤ 2 := cap t
    rw [eq,sum_const,nsmul_eq_mul]
    change (n t:ℝ)*φ t = φ t + if n t = 2 then φ t else 0
    rcases (show n t = 1 ∨ n t = 2 by omega) with hh|hh
    · simp [hh]
    · simp [hh,two_mul]
  have ct : (U.card:ℝ) = (V.card:ℝ)+(W.card:ℝ) := by
    simpa using split (fun _ => 1)
  have hv := moment_one h
  change (V.card:ℝ)^3 - V.card ≤ 12*∑ t ∈ V, (z t)^2 at hv
  have hw := moment_one (h.subset sub)
  have convex : 0 ≤ ((V.card:ℝ)+W.card)*((V.card:ℝ)-W.card)^2 := by positivity
  rw [ct,split (fun t => (z t)^2)]
  linarith only [hv,hw,convex]

end ArcLift
