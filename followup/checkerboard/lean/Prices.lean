import Support
import Middle

open MeasureTheory intervalIntegral
namespace Board
noncomputable section

variable (r : Root)

def Xprice (P : ℝ → ℝ) (t : ℝ) := P (p r + m r*t)
def Yprice (P : ℝ → ℝ) (t : ℝ) := P (1-m r*t)

theorem point_cost {P Q : ℝ → ℝ} (hc : Covers P Q) (u : Atom) (hu : u ∈ atoms)
    {s x : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) s) :
    1 ≤ Xprice r P (coord r u Vertex.u s x) + Yprice r P (coord r u Vertex.v s x) +
      Xprice r Q (coord r u posDiag s x) + Xprice r Q (coord r u negDiag s x) := by
  obtain ⟨v,l,g₀⟩ := coord_bounds r u hu hs hx
  rw [coords_plus] at g₀
  rw [coords_sub] at l
  have hy := mul_nonneg (mpos r).le v
  have ha := mul_le_mul_of_nonneg_left l (mpos r).le
  have hb := mul_le_mul_of_nonneg_left g₀ (mpos r).le
  have h₁ := support_high r
  have h₂ := hpos r
  unfold g at h₁
  unfold Xprice Yprice p at *
  have h := hc (A r*m r+m r*coord r u Vertex.u s x) (1-m r*coord r u Vertex.v s x)
    (by linarith) (by linarith) (by linarith)
  rw [coords_plus,coords_sub]
  ring_nf at h ⊢
  linarith only [h]

theorem simplex_cost {P Q : ℝ → ℝ} (hp : Continuous P) (hq : Continuous Q)
    (hc : Covers P Q) (u : Atom) (hu : u ∈ atoms) :
    1 ≤ triangle r Vertex.u u (Xprice r P) + triangle r Vertex.v u (Yprice r P) +
        triangle r posDiag u (Xprice r Q) + triangle r negDiag u (Xprice r Q) := by
  have cq : Continuous (Xprice r Q) := by unfold Xprice; fun_prop
  have cp : Continuous (Xprice r P) := by unfold Xprice; fun_prop
  have cy : Continuous (Yprice r P) := by unfold Yprice; fun_prop
  have cf (a : Vertex → Z) (F : ℝ → ℝ) (h : Continuous F) :
      Continuous (fun s => ∫ x in (0:ℝ)..s, 6*x*F (coord r u a s x)) :=
    fiber_cont _ _ _ _ h
  have ci (s : ℝ) (a : Vertex → Z) (F : ℝ → ℝ) (h : Continuous F) :
      Continuous (fun x => 6*x*F (coord r u a s x)) := by
    unfold coord line
    fun_prop
  have one : (1:ℝ) = ∫ s in (0:ℝ)..1, ∫ x in (0:ℝ)..s, 6*x := by
    have q := (simplex_formula 0 0 0 0).symm
    norm_num [H₄,ways] at q
    exact q
  conv_lhs => rw [one]
  have rep (f : Vertex → Z) (F : ℝ → ℝ) : triangle r f u F =
      ∫ s in (0:ℝ)..1, ∫ x in (0:ℝ)..s, 6*x*F (coord r u f s x) := rfl
  rw [rep,rep,rep,rep]
  rw [← integral_add ((cf Vertex.u _ cp).intervalIntegrable _ _) ((cf Vertex.v _ cy).intervalIntegrable _ _),
      ← integral_add (((cf Vertex.u _ cp).add (cf Vertex.v _ cy)).intervalIntegrable _ _)
        ((cf posDiag _ cq).intervalIntegrable _ _),
      ← integral_add ((((cf Vertex.u _ cp).add (cf Vertex.v _ cy)).add
        (cf posDiag _ cq)).intervalIntegrable _ _) ((cf negDiag _ cq).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (continuous_parametric_intervalIntegral_of_continuous
      (by unfold Function.uncurry; fun_prop) continuous_id).intervalIntegrable _ _
  · exact ((((cf Vertex.u _ cp).add (cf Vertex.v _ cy)).add (cf posDiag _ cq)).add
      (cf negDiag _ cq)).intervalIntegrable _ _
  intro s hs
  dsimp only
  rw [← integral_add ((ci s Vertex.u _ cp).intervalIntegrable _ _) ((ci s Vertex.v _ cy).intervalIntegrable _ _),
      ← integral_add (((ci s Vertex.u _ cp).add (ci s Vertex.v _ cy)).intervalIntegrable _ _)
        ((ci s posDiag _ cq).intervalIntegrable _ _),
      ← integral_add ((((ci s Vertex.u _ cp).add (ci s Vertex.v _ cy)).add
        (ci s posDiag _ cq)).intervalIntegrable _ _) ((ci s negDiag _ cq).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on hs.1
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact ((((ci s Vertex.u _ cp).add (ci s Vertex.v _ cy)).add (ci s posDiag _ cq)).add
      (ci s negDiag _ cq)).intervalIntegrable _ _
  intro x hx
  have h := mul_le_mul_of_nonneg_left (point_cost r hc u hu hs hx)
    (show 0 ≤ 6*x from mul_nonneg (by norm_num) hx.1)
  simpa only [mul_add,mul_one,coord] using h

end
end Board
