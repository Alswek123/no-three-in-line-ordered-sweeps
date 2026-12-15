import LargeImage

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p B : Bi K}

theorem dual_arith {r b : ℕ}
    (h : ∀ n, 0 < n → b ≤ n+1 → tri (n+1) ≤ tri (n+1-b) + r * (n*(r-1)+1)) :
    b ≤ r*(r-1) := by
  by_contra! lt
  let n := b*b + r + 1
  have hl : b ≤ b*b := by nlinarith [Nat.le_self_pow (by decide : 2≠0) b]
  have e : b ≤ n+1 := by unfold n;omega
  have h1 := h n (by unfold n;omega) e
  rw [tri_split e] at h1
  have h2 := Nat.mul_le_mul_left b (Nat.add_sub_of_le e).ge
  have h3 := Nat.mul_le_mul_right n (show r*(r-1)+1 ≤ b from lt)
  have h4 : n = b*b+r+1 := rfl
  nlinarith only [h1,h2,h3,h4,Nat.zero_le (tri b),Nat.zero_le b]

theorem dual_cap (hp : p ≠ 0) (hb : B ≠ 0)
    (min : ∀ Q, Almost (tangents p) Q → B ∣ Q) : td B ≤ td p * (td p-1) := by
  apply dual_arith
  intro n hn e
  let v := byForm B (plane K (n+1-td B))
  have mem : ∀ a,v a ∈ plane K (n+1) := by
    intro a
    have d := mult_space (p:=B) a.property
    rw [Nat.sub_add_cancel e] at d
    exact d
  let w := v.codRestrict _ mem
  have hu : finrank K (LinearMap.ker (onDual p n)) ≤ finrank K (plane K (n+1-td B)) := by
    refine in_image_bound (K:=K) (V:=plane K (n+1)) (A:=plane K (n+1-td B)) _ w ?_
    intro Q hQ
    obtain ⟨f,hf⟩ := min _ (onDual_zero hQ)
    have hf' := Q.property
    rw [hf] at hf'
    have he : f ∈ plane K (n+1-td B) :=
      mul_preimage hb (by rw [Nat.sub_add_cancel e];exact hf')
    exact ⟨⟨f,he⟩,Subtype.ext hf.symm⟩
  rw [plane_rank] at hu
  exact (dual_lower hp n hn).trans (Nat.add_le_add_right hu _)

/-- An elementary degree estimate for the reduced equation of the tangent image.
Finite exceptional subsets have no effect on its degree. -/
theorem dual_exists [Infinite K] (hp : p ≠ 0) :
    ∃ B, Squarefree B ∧ Almost (tangents p) B ∧ td B ≤ td p * (td p-1) := by
  by_cases hex : ∃ Q, Q ≠ 0 ∧ Almost (tangents p) Q
  · obtain ⟨Q,nq,hq⟩ := hex
    obtain ⟨B,hb,ha,hmin⟩ := least_almost nq hq
    exact ⟨B,hb,ha,dual_cap hp hb.ne_zero hmin⟩
  have h := dual_cap hp (B:=C (X ^ (td p * (td p-1)+1))) (by simp)
    (fun Q h => by
      have e : Q = 0 := by_contra fun ne => hex ⟨Q,ne,h⟩
      rw [e];exact dvd_zero _)
  rw [td_C,natDegree_X_pow] at h
  omega

end Larger

end OddSecants
