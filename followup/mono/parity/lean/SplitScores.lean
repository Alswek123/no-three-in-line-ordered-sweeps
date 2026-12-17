import SplitClass

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! Arithmetic and the geometric majorants. Both integer records are
supplied as bounds. The exhaustive C++ calculation lies outside Lean. -/

def cost (V N P : ℝ) := V / (N * P^2)

theorem test_half (V : ℝ) (hV : V ≤ 237353374253137) :
    608/1000 * cost V 11200 (2^17) < 3/4 := by
  unfold cost
  norm_num
  linarith

theorem test_strip (V : ℝ) (hV : V ≤ 1017228931343574) :
    608/1000 * cost V 12000 (2^18) < 3/4 := by
  unfold cost
  norm_num
  linarith

theorem signed_squares (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg : x ≤ 4/5*y) : 8*x^2+4*y^2 ≤ 12*y^2 := by
  have h : x ≤ y := by linarith
  nlinarith

theorem mixed_rate (G : ℝ) (h : 608/1000 * G < 3/4) :
    8*G ≤ 6*(1000/608) := by linarith

theorem all_rate (G F : ℝ) (hg : 0 ≤ G) (hf : 0 ≤ F) (hb : G ≤ 4/5*F)
    (h : F ≤ 15) : 8*G^2 + 4*F^2 ≤ 12*15^2 := by
  exact (signed_squares G F hg hf hb).trans (by nlinarith)

theorem risk_slack {R G E : ℝ} (hg : 608/1000 * G < 3/4)
    (hE : E ≤ 3/100000000)
    (hR : R ≤ (8*G+6*1800*E)/Real.pi^2) :
    R < 999914/1000000 := by
  have h₀ : (3.141592:ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have h₁ : (3.141592:ℝ)^2 < Real.pi^2 := by
    exact pow_lt_pow_left₀ h₀ (by norm_num) (by decide)
  apply lt_of_le_of_lt hR
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < Real.pi^2)]
  linarith only [mixed_rate G hg, h₁, hE]

theorem savings (R : ℝ) (hr : R < 999914/1000000) :
    R < 1-8/100000-5/1000000 ∧ (7:ℝ)/100000 < 8/100000 :=
  ⟨by linarith,by norm_num⟩

theorem middle_only (S : ℝ) (hs : S < 4.9995) :
    S*(1/5) < 1-8/100000-5/1000000 := by linarith

theorem width_extra (X Y Z : ℝ) (hx : X ≤ 1/100000000) (hy : Y ≤ 1/100000000)
    (hz : Z ≤ 1/100000000) : X+Y+Z ≤ 3/100000000 := by linarith

theorem edge_relax {a b c t z r p h : ℝ} (e : a*(z-t*r)+b*r ≤ c)
    (ep : p ≤ b-a*t) (eh : c-a*z ≤ h) (hr : 0 ≤ r) :
    p*r ≤ h := by
  nlinarith only [e,eh,mul_le_mul_of_nonneg_right ep hr]

theorem edge_bound {a b c t z r p h : ℝ} (ep : b-a*t ≤ p)
    (eh : c+a*z ≤ h) (hr : 0 ≤ r) :
    a*(z-t*r)+b*r+c ≤ h+p*r := by
  nlinarith only [eh,mul_le_mul_of_nonneg_right ep hr]

theorem trapezoid (l r x y s : ℝ) (hx : l ≤ x) (hy : r ≤ y)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (hs : 0 ≤ s) (hk : s ≤ 1) :
    max 0 ((1-s)*l+s*r) ≤ (1-s)*x+s*y := by
  apply max_le
  · exact add_nonneg (mul_nonneg (by linarith) nx) (mul_nonneg hs ny)
  exact add_le_add (mul_le_mul_of_nonneg_left hx (by linarith)) (mul_le_mul_of_nonneg_left hy hs)

end Layers
end Reveal
