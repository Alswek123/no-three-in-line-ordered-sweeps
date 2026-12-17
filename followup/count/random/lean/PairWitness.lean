import InfoLoss

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

/-! Weighted union bound with an explicit charge for repeated witnesses.
Here S is a space of ordered predictions, T a finite set of past sites.
W e consists of those past sites which obstruct prediction e. -/
variable {E R : Type} [DecidableEq R]

def double (W : Finset R) (x y : R) : ℝ :=
  if x ∈ W ∧ y ∈ W ∧ x ≠ y then 1 else 0

theorem double_formula {W T : Finset R} (h : W ⊆ T) :
    ∑ x ∈ T, ∑ y ∈ T, double W x y = (W.card:ℝ)^2 - W.card := by
  have e (x y : R) :
      double W x y =
      (if x ∈ W then (1:ℝ) else 0)*(if y ∈ W then 1 else 0) -
      (if x = y then (if x ∈ W then 1 else 0) else 0) := by
    by_cases he : x = y
    · subst y
      by_cases hx : x ∈ W <;> simp [double,hx]
    · by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> simp [double,hx,hy,he]
  have eq : ∑ x ∈ T, (if x ∈ W then (1:ℝ) else 0) = W.card := by
    rw [← sum_filter,show T.filter (fun x => x ∈ W) = W by
      ext x; exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨h a,a⟩⟩]
    simp
  have r (x : R) (hx : x ∈ T) :
      ∑ y ∈ T, double W x y =
        (if x ∈ W then (1:ℝ) else 0)*W.card - (if x ∈ W then 1 else 0) := by
    simp_rw [e]
    rw [sum_sub_distrib,← mul_sum,eq,sum_ite_eq_of_mem T x (fun _ => if x ∈ W then (1:ℝ) else 0) hx]
  rw [sum_congr rfl r,sum_sub_distrib,← sum_mul,eq]
  ring

theorem repeated_witness (S : Finset E) (T : Finset R)
    (W : E → Finset R) (hW : ∀ e ∈ S, W e ⊆ T)
    (p : E → ℝ) (hp : ∀ e ∈ S, 0 ≤ p e)
    (C : R → R → ℝ)
    (hc : ∀ x ∈ T, ∀ y ∈ T, ∑ e ∈ S, p e * double (W e) x y ≤ C x y) :
    ∑ e ∈ S, p e * ((W e).card:ℝ) ≤
    (∑ e ∈ S, if W e = ∅ then 0 else p e) + ∑ x ∈ T, ∑ y ∈ T, C x y := by
  have h (e : E) (he : e ∈ S) :
      p e * ((W e).card:ℝ) ≤ (if W e = ∅ then 0 else p e) +
        ∑ x ∈ T, ∑ y ∈ T, p e * double (W e) x y := by
    simp only [← mul_sum]
    rw [double_formula (hW e he)]
    by_cases hh : W e = ∅
    · simp [hh]
    · rw [if_neg hh]
      linarith only [mul_nonneg (hp e he) (sq_nonneg (((W e).card:ℝ)-1))]
  have a := sum_le_sum h
  rw [sum_add_distrib,sum_comm (s:=S) (t:=T)] at a
  apply a.trans
  apply add_le_add le_rfl
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  exact sum_le_sum fun y hy => hc x hx y hy

end Shuffle
end Reveal
