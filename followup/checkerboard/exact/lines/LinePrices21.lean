import LineMeasure
import Middle
/-! Use the normalized line law as the outside component of the folded cover. -/
open MeasureTheory intervalIntegral
namespace Board
open Lines (sample X Y S T Link mixture links scale edgeMass continuous_projections)
noncomputable section

variable (r : Root)

def Xprice (P : ℝ → ℝ) (t : ℝ) := P (p r + m r*t)
def Yprice (P : ℝ → ℝ) (t : ℝ) := P (1-m r*t)

theorem point_cost {P Q : ℝ → ℝ} (hc : Covers P Q) (u : Link) (hu : u ∈ links)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ Xprice r P (sample r X u t) + Yprice r P (sample r Y u t) +
      Xprice r Q (sample r S u t) + Xprice r Q (sample r T u t) := by
  obtain ⟨_,v,l,g₀⟩ := Lines.bounded r hu ht
  rw [Lines.sum_coord] at g₀
  rw [Lines.diff_coord] at l
  have hy := mul_nonneg (mpos r).le v.1
  have ha := mul_le_mul_of_nonneg_left l (mpos r).le
  have hb := mul_le_mul_of_nonneg_left g₀ (mpos r).le
  have h₁ := support_high r
  have h₂ := hpos r
  unfold g at h₁
  unfold Xprice Yprice p at *
  have h := hc (A r*m r+m r*sample r X u t) (1-m r*sample r Y u t)
    (by linarith) (by linarith) (by linarith)
  rw [Lines.sum_coord,Lines.diff_coord]
  ring_nf at h ⊢
  linarith only [h]

theorem link_cost {P Q : ℝ → ℝ} (hp : Continuous P) (hq : Continuous Q)
    (hc : Covers P Q) (u : Link) (hu : u ∈ links) :
    1 ≤ (∫ t in (0:ℝ)..1, Xprice r P (sample r X u t)) +
        (∫ t in (0:ℝ)..1, Yprice r P (sample r Y u t)) +
        (∫ t in (0:ℝ)..1, Xprice r Q (sample r S u t)) +
        (∫ t in (0:ℝ)..1, Xprice r Q (sample r T u t)) := by
  have a : Continuous (fun t => Xprice r P (sample r X u t)) := by
    unfold Xprice sample Lines.along
    fun_prop
  have b : Continuous (fun t => Yprice r P (sample r Y u t)) := by
    unfold Yprice sample Lines.along
    fun_prop
  have c : Continuous (fun t => Xprice r Q (sample r S u t)) := by
    unfold Xprice sample Lines.along
    fun_prop
  have d : Continuous (fun t => Xprice r Q (sample r T u t)) := by
    unfold Xprice sample Lines.along
    fun_prop
  rw [← integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
      ← integral_add ((a.add b).intervalIntegrable _ _) (c.intervalIntegrable _ _),
      ← integral_add (((a.add b).add c).intervalIntegrable _ _) (d.intervalIntegrable _ _)]
  convert integral_mono_on (μ:=volume) (f:=fun _ => (1:ℝ)) (a:=0) (b:=1) zero_le_one
    (continuous_const.intervalIntegrable _ _)
    ((((a.add b).add c).add d).intervalIntegrable _ _) _ using 1
  · simp
  intro t ht
  exact point_cost r hc u hu ht

theorem mix_cost {P Q : ℝ → ℝ} (hp : Continuous P) (hq : Continuous Q) (hc : Covers P Q) :
    1 ≤ mixture r X (Xprice r P) + mixture r Y (Yprice r P) +
      (mixture r S (Xprice r Q) + mixture r T (Xprice r Q)) := by
  unfold mixture Lines.bill
  rw [← add_assoc, ← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
  conv_lhs => rw [← Lines.unit_mass r]
  apply List.sum_le_sum
  intro u hu
  dsimp only
  rw [←mul_add, ←mul_add, ←mul_add]
  exact le_mul_of_one_le_right (Lines.mass_pos r u hu).le (link_cost r hp hq hc u hu)

end
end Board
