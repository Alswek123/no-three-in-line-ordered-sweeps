import StepBounds

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse

variable {d t q z : ℕ}

theorem strict_cap (hd : 2 ≤ d) (hq : Wide d q) (ht : t ≤ d)
    (hz : z ≤ 73*d)
    (i : q+1+z*(q+1) ≤ (t+1)*(q+1)+z*(z+3)) : z ≤ t := by
  have hh := wide_le hd hq
  by_contra! big
  have small : (t+1)*(t+4) < q+1 := by
    unfold Wide at hq
    nlinarith [Nat.mul_le_mul (Nat.add_le_add_right ht 1) (Nat.add_le_add_right ht 4)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ z by omega)
  subst z
  have f : t+1+k+(t+1)+3 ≤ q+1 := by omega
  nlinarith only [i,small,Nat.mul_le_mul_left k f]

theorem small_or_large (hd : 2 ≤ d) (hq : Wide d q) {k : ℕ}
    (lo : d+2 ≤ k) (hi : k+d ≤ q) :
    (d+1)*(q+1)+k^2 < k*(q+2) := by
  have le := wide_le hd hq
  unfold Wide at hq
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le lo
  subst k
  nlinarith [Nat.mul_le_mul_left x hi]

theorem sharp_range (hd : 2 ≤ d) (hq : Wide d q) {k : ℕ}
    (lo : d+2 ≤ k) (hi : k+d ≤ q+1) :
    base d q+k^2 ≤ k*(q+2) ∧ (base d q+k^2 = k*(q+2) → k+d=q+1) := by
  have e := wide_le hd hq
  have u : q+1-d+d=q+1 := by omega
  unfold base
  by_cases h : k+d=q+1
  · have t : k=q+1-d := by omega
    rw [← t]
    exact ⟨by nlinarith,fun _ => h⟩
  have s := small_or_large hd hq lo (show k+d ≤ q by omega)
  have cut := Nat.mul_le_mul_left (d+1) (show q+1-d ≤ q+1 by omega)
  exact ⟨by omega,by omega⟩

end Larger.Inverse

end OddSecants
