import Prices
open MeasureTheory intervalIntegral
namespace Board
noncomputable section

variable (r : Root)

theorem mix_cost {P Q : ℝ → ℝ} (hp : Continuous P) (hq : Continuous Q) (hc : Covers P Q) :
    1 ≤ mixture r Vertex.u (Xprice r P) + mixture r Vertex.v (Yprice r P) +
      (mixture r posDiag (Xprice r Q) + mixture r negDiag (Xprice r Q)) := by
  unfold mixture combine
  rw [← add_assoc, ← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
  conv_lhs => rw [← probabilities_sum r]
  apply List.sum_le_sum
  intro u hu
  dsimp only
  rw [←mul_add, ←mul_add, ←mul_add]
  exact le_mul_of_one_le_right (probability_pos r u hu).le (simplex_cost r hp hq hc u hu)

theorem xcost {P : ℝ → ℝ} (hp : Continuous P) (a b : ℝ) :
    m r * (∫ t in a..b, Xprice r P t) =
      prim P (m r*b + p r) - prim P (m r*a + p r) := by
  unfold Xprice
  simp_rw [add_comm (p r)]
  rw [integral_comp_mul_add P (mpos r).ne', smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (mpos r).ne', one_mul]
  exact primitive hp _ _

theorem ycost {P : ℝ → ℝ} (hp : Continuous P) :
    m r * (∫ t in (0:ℝ)..1, Yprice r P t) = prim P 1 - prim P (d r) := by
  have hy : Yprice r P = fun t => P (-m r*t+1) := by
    ext t
    unfold Yprice
    congr 1
    ring
  rw [hy, integral_comp_mul_add P (neg_ne_zero.mpr (mpos r).ne'), smul_eq_mul,
    ← mul_assoc, inv_neg, mul_neg, mul_inv_cancel₀ (mpos r).ne', mul_one, mul_zero,
    zero_add, neg_add_eq_sub, neg_one_mul, ← primitive hp]
  unfold span d
  rw [integral_symm (a:=1) (b:=1-m r)]

theorem outside {P Q : ℝ → ℝ} (hp : Continuous P) (hq : Continuous Q) (hc : Covers P Q) :
    m r ≤ prim P (c r) - prim P (p r) + (prim P 1 - prim P (d r)) +
        ((prim Q (e r) - prim Q 0) + (prim Q (g r) - prim Q (f r))) := by
  have hx := (continuous_projections r (Xprice r P) (by unfold Xprice; fun_prop)).1
  have hy := (continuous_projections r (Yprice r P) (by unfold Yprice; fun_prop)).2.1
  have hz := (continuous_projections r (Xprice r Q) (by unfold Xprice; fun_prop)).2.2
  have cost := mul_le_mul_of_nonneg_left (mix_cost r hp hq hc) (mpos r).le
  rw [hx,hy,hz,mul_one,mul_add,mul_add,mul_add,xcost r hp,ycost r hp,xcost r hq,xcost r hq,
      mul_one,mul_zero,zero_add,add_comm (m r) (p r),
      show m r * -gap r+p r=e r by unfold e h; ring,
      show m r * -A r+p r=0 by unfold p; ring,
      show m r * G r+p r=g r by unfold g; ring,
      show m r * gap r+p r=f r by unfold f h; ring] at cost
  exact cost

theorem sharp_lower {P Q : ℝ → ℝ} (hp : Continuous P) (hq : Continuous Q)
    (posP : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ P x) (posQ : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ Q x)
    (hc : Covers P Q) :
    alpha r ≤ 4*((∫ t in (0:ℝ)..1, P t) + (∫ t in (0:ℝ)..1, Q t)) := by
  have skip := prim_mono hp posP le_rfl (ppos r).le
    (by linarith [mass_balance r, mpos r, hpos r])
  have p₀ : prim P 0 = 0 := by simp [prim]
  have q₀ : prim Q 0 = 0 := by simp [prim]
  change alpha r ≤ 4*(prim P 1 + prim Q 1)
  linarith only [outside r hp hq hc, middle r hp hq hc posQ, alpha_total r, skip, p₀, q₀]

theorem checkerboard_continuous_lower :
    ∃ z : ℝ, 401*z^3-1744*z^2+2240*z-768=0 ∧
      1.5768233968738 < z ∧ z < 1.5768233968739 ∧
      ∀ P Q : ℝ → ℝ, Continuous P → Continuous Q →
        (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ P x) → (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ Q x) →
        (∀ x y : ℝ, x ≤ y → y ≤ 1 → 1 ≤ x+y →
          1 ≤ P x + P y + Q (x+y-1) + Q (1+x-y)) →
        z ≤ 4*((∫ t in (0:ℝ)..1, P t) + (∫ t in (0:ℝ)..1, Q t)) := by
  obtain ⟨r⟩ := rootExists
  exact ⟨alpha r, alpha_cubic r, (alpha_range r).1, (alpha_range r).2,
    fun _ _ => sharp_lower r⟩

#print axioms checkerboard_continuous_lower
end
end Board
