import Board40
import IntegerGap

/-! Finite exact values of the integer four-direction relaxation. -/
namespace Prellberg
open Conic

def fourSet (n : ℕ) (e : ℤ) (S : Finset Point) : Prop :=
  S ⊆ cells n e ∧ feasible n e (fun p => if p ∈ S then 1 else 0)

def fourExact (n : ℕ) (e : ℤ) (k : ℕ) : Prop :=
  (∃ S, fourSet n e S ∧ S.card = k) ∧
  (∀ S, fourSet n e S → S.card ≤ k)

namespace Four
noncomputable section
open Board

def number : List Point → (Point → ℤ) → ℤ → ℕ
  | [],_,_ => 0
  | q::l,f,i => (if f q=i then 1 else 0)+number l f i

def ok (l : List Point) (n : ℕ) (b : ℤ) (f : Point → ℤ) :=
  ∀ j ∈ List.range n, number l f (b+j) ≤ 2

instance checkOK (l : List Point) (n : ℕ) (b : ℤ) (f : Point → ℤ) :
    Decidable (ok l n b f) := by unfold ok; infer_instance

theorem sum_hit {l : List Point} (d : l.Nodup) (f : Point → ℤ) (i : ℤ) :
    (∑ p ∈ l.toFinset, if f p=i then (1:ℝ) else 0) = number l f i := by
  induction l with
  | nil => simp [number]
  | cons q l ih =>
    obtain ⟨h,s⟩ := List.nodup_cons.mp d
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using h),ih s,number]
    split <;> simp

theorem fits {n : ℕ} {e : ℤ} (l : List Point)
    (d : l.Nodup)
    (on : ∀ a ∈ l, 0 ≤ a.1 ∧ a.1 < n ∧ 0 ≤ a.2 ∧ a.2 < n ∧ (a.1+a.2)%2=e)
    (h₁ : ok l n 0 Prod.fst) (h₂ : ok l n 0 Prod.snd)
    (h₃ : ok l (2*n) 0 (fun p => p.1+p.2))
    (h₄ : ok l (2*n) (-(n:ℤ)) (fun p => p.1-p.2)) :
    ∃ S, fourSet n e S ∧ S.card=l.length := by
  have sub : l.toFinset ⊆ cells n e := by
    intro p hp
    have := on p (List.mem_toFinset.mp hp)
    simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico]
    omega
  have charge {m : ℕ} {b : ℤ} (f : Point → ℤ) (h : ok l m b f)
      (valid : ∀ p ∈ l, b ≤ f p ∧ f p < b+m) (i : ℤ) :
      (∑ p ∈ cells n e, if f p=i then (if p ∈ l.toFinset then (1:ℝ) else 0) else 0) ≤ 2 := by
    rw [← Finset.sum_subset sub (by intro p _ hp; simp [hp])]
    have g (p : Point) (hp : p ∈ l.toFinset) :
        (if f p=i then (if p ∈ l.toFinset then (1:ℝ) else 0) else 0) =
        (if f p=i then (1:ℝ) else 0) := by simp [hp]
    rw [Finset.sum_congr rfl g]
    by_cases hi : b ≤ i ∧ i < b+m
    · have c := h (i-b).toNat (List.mem_range.mpr (by omega))
      rw [show b+((i-b).toNat:ℤ)=i by omega] at c
      rw [sum_hit d f i]
      exact_mod_cast c
    have no (p : Point) (hp : p ∈ l.toFinset) : f p ≠ i := by
      have := valid p (List.mem_toFinset.mp hp)
      omega
    rw [Finset.sum_eq_zero (fun p hp => if_neg (no p hp))]
    norm_num
  refine ⟨l.toFinset,⟨sub,fun p _ => ?_,charge _ h₁ ?_,charge _ h₂ ?_,
      charge _ h₃ ?_,charge _ h₄ ?_⟩, List.toFinset_card_of_nodup d⟩
  · by_cases t : p ∈ l.toFinset <;> simp [t]
  all_goals
    intro p hp
    have := on p hp
    omega

theorem upper {n k : ℕ} {e : ℤ} (hn : 6 ≤ n) (he : e=0 ∨ e=1)
    (v : n*(1.5768233968739:ℝ) ≤ k+1) :
    ∀ S, fourSet n e S → S.card ≤ k := by
  rintro S ⟨m,h⟩
  obtain ⟨r⟩ := rootExists
  have u := gap_four (r:=r) (by omega) he (by omega) m h
  have g : (S.card:ℝ) < k+1 := by
    linarith only [u,v,mul_le_mul_of_nonneg_left (alpha_range r).2.le (Nat.cast_nonneg n),
      show 0 ≤ 1/(3000*Real.sqrt n) by positivity]
  exact Nat.le_of_lt_succ (by exact_mod_cast g)

theorem upper40 {e : ℤ} (he : e=0 ∨ e=1) :
    ∀ S, fourSet 40 e S → S.card ≤ 62 := by
  rintro S ⟨m,h⟩
  have w : ∃ j : ℕ, (∑ p ∈ cells 40 e, (Board40.probe e p:ℝ)*
      (if p ∈ S then (1:ℝ) else 0)) = j := by
    refine ⟨∑ p ∈ cells 40 e, if p ∈ S then Board40.probe e p else 0,?_⟩
    simp [mul_ite]
  have z := Board40.four he h w
  rw [← Finset.sum_subset m (by intro p _ hp; simp [hp])] at z
  have r : (S.card:ℝ) < 63 := by simpa using z
  exact Nat.le_of_lt_succ (by exact_mod_cast r)

end
end Four
end Prellberg
