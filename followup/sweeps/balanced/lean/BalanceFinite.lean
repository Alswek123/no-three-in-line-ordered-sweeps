import BalanceSets

namespace Balance
open Finset
set_option maxHeartbeats 6200000
set_option maxRecDepth 5000

/- Finite weighted rows over a common positive integer denominator. -/
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def totalFor (R : Finset (ℕ × Finset ι)) (P : Finset ι → Prop)
    [DecidablePred P] : ℕ := ∑ r ∈ R, if P r.2 then r.1 else 0

theorem count_law (R : Finset (ℕ × Finset ι)) (P : Finset ι → Prop)
    {D k q : ℕ} {g : ι → ℕ} (hd : 0 < D)
    (norm : ∑ r ∈ R, r.1 = D)
    (hp : ∀ r ∈ R, P r.2 ∧ (r.2.card = k ∨ r.2.card = k+1))
    (hm : ∀ i, totalFor R (fun T => i ∈ T) = g i)
    (hh : totalFor R (fun T => T.card = k+1) = q) :
    SetLaw P (fun i => (g i : ℚ)/D) k ((q:ℚ)/D) := by
  classical
  let w := fun T => ∑ r ∈ R, ((r.1:ℚ)/D) * pointMass r.2 T
  have hD : (0:ℚ) < D := by exact_mod_cast hd
  have applyW : ∀ f : Finset ι → ℚ, (∑ T, w T*f T) =
      ∑ r ∈ R, (r.1:ℚ)/D * f r.2 := by
    intro f
    unfold w
    simp_rw [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => mass_apply _ _ _
  have applyI (p : Finset ι → Prop) [DecidablePred p] :
      (∑ T, w T*(if p T then 1 else 0)) = (totalFor R p:ℚ)/D := by
    rw [applyW]
    unfold totalFor
    rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro r _
    split <;> simp [div_eq_mul_inv]
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro T
    apply sum_nonneg
    intro r _
    apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) hD.le)
    unfold pointMass
    split <;> norm_num
  · have h := applyW (fun _ => 1)
    have hn : (∑ r ∈ R, (r.1:ℚ)) = D := by exact_mod_cast norm
    simp only [mul_one,div_eq_mul_inv,← sum_mul,hn,mul_inv_cancel₀ hD.ne'] at h
    exact h
  · intro T ht
    by_contra hu
    apply ht
    apply sum_eq_zero
    intro r hr
    have u : T ≠ r.2 := fun eq => hu (eq.symm ▸ hp r hr)
    simp [pointMass,u]
  · intro i
    simpa only [ind,hm] using applyI (fun T => i ∈ T)
  · simpa [mul_ite,hh] using applyI (fun T => T.card = k+1)

end Balance
