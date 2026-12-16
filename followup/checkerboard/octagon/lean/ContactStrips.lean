import Integral

/-! Elementary bounds for points near a line. The lattice step assumed
here is only one. Sign folding can at most double the bound. -/
namespace ContactBoard
noncomputable section
open Prellberg Prellberg.Conic
open scoped Classical

variable {S : Finset Point} {n : ℕ} {r : ℝ}

def straight (f : Point → ℤ) : Prop :=
  ∀ a b c : Point, f a = f b → f a = f c → det a b c = 0

def count (S : Finset Point) (P : Point → Prop) := ((S.filter P).card:ℝ)

lemma count_le {P Q : Point → Prop} (h : ∀ x ∈ S, P x → Q x) : count S P ≤ count S Q := by
  unfold count
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨a,h x a b⟩

lemma count_or (S : Finset Point) (P Q : Point → Prop) :
    count S (fun x => P x ∨ Q x) ≤ count S P + count S Q := by
  unfold count
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _))
  intro x hx
  simp only [Finset.mem_union,Finset.mem_filter] at hx ⊢
  tauto

theorem range_card (T : Finset ℤ) (r : ℝ) (hr : 0 ≤ r) (z : ℝ)
    (h : ∀ a ∈ T, |(a:ℝ)-z| ≤ r) : (T.card:ℝ) ≤ 2*r+1 := by
  by_cases ne : T.Nonempty
  · let a := T.min' ne
    let b := T.max' ne
    have ha : a ∈ T := T.min'_mem ne
    have hb : b ∈ T := T.max'_mem ne
    have hab : a ≤ b := T.min'_le b hb
    have f : T ⊆ Finset.Icc a b := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨T.min'_le p hp,T.le_max' p hp⟩
    have c := Finset.card_le_card f
    rw [Int.card_Icc] at c
    have l : (T.card:ℤ) ≤ b+1-a := by omega
    have v : (T.card:ℝ) ≤ (b:ℝ)+1-a := by exact_mod_cast l
    linarith only [v,(abs_le.mp (h _ ha)).1,(abs_le.mp (h _ hb)).2]
  rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.cast_zero]
  positivity

theorem interval_count (hs : noThree S) {f : Point → ℤ} (hf : straight f)
    (hr : 0 ≤ r) (z : ℝ) :
    count S (fun x => |(f x:ℝ)-z| ≤ r) ≤ 4*r+2 := by
  let T := S.filter fun x => |(f x:ℝ)-z| ≤ r
  let U := T.image f
  have sub : T ⊆ S := Finset.filter_subset _ _
  have h : noThree T := by
    intro x hx y hy z hz
    exact hs x (sub hx) y (sub hy) z (sub hz)
  have u := range_card U r hr z (by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hx).2)
  have c : T.card ≤ 2*U.card :=
    Finset.card_le_mul_card_image_of_maps_to (f:=f)
      (fun x hx => Finset.mem_image_of_mem f hx) 2
      (fun k _ => by exact_mod_cast intercept h f hf k)
  have y : (T.card:ℝ) ≤ 2*U.card := by exact_mod_cast c
  change (T.card:ℝ) ≤ _
  linarith only [u,y]

def face (n : ℕ) (i : ℤ) := 1-|(i:ℝ)|/n

theorem strip_count (hs : noThree S) {f : Point → ℤ} (hf : straight f)
    (hn : 1 ≤ n) (hr : 0 ≤ r) (b : ℝ) :
    count S (fun x => |face n (f x)-b| ≤ r) ≤ 8*n*r+4 := by
  let z := (n:ℝ)*(1-b)
  have hn' : 0 < (n:ℝ) := by positivity
  let P := fun t : ℝ => fun x => |(f x:ℝ)-t| ≤ (n:ℝ)*r
  apply le_trans (b:=count S (fun x => P z x ∨ P (-z) x))
  · refine count_le ?_
    intro x _ h
    unfold face at h
    have a := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hn'.le
    have c := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hn'.le
    field_simp at a c
    unfold P z
    rcases le_total 0 (f x:ℝ) with k|k
    · left
      rw [abs_of_nonneg k] at a c
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    right
    rw [abs_of_nonpos k] at a c
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (count_or S (P z) (P (-z))).trans ?_
  have a (t : ℝ) : count S (P t) ≤ 4*((n:ℝ)*r)+2 := interval_count hs hf (by positivity) t
  linarith only [a z,a (-z)]

end
end ContactBoard
