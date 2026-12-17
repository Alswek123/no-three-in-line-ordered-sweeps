import DiamondClip
import Mathlib.Data.Real.Pi.Bounds

open Finset
noncomputable section
namespace Reveal
namespace Diamond

/-! Numerical implications of the bounds on the dual integrals.
The geometric inequalities and the evaluation of the tables are external. -/
open scoped Real
set_option maxHeartbeats 1000000

def constant (z f g c : ℝ) := 2*c^2 * max (z - f/c) 0 ^ 3 / (π*g)^2

theorem pi_upper : π < (355:ℝ)/113 := by
  exact Real.pi_lt_d20.trans (by norm_num)

theorem weaken {z f g c d t B k : ℝ} (hc : 0 < c) (h : c ≤ d) (hf : 0 ≤ f)
    (ht : 0 ≤ t) (hg : 0 < g) (hb : g ≤ B)
    (hv : k < t * (2*c^2 * max (z - f/c) 0 ^ 3 / ((355/113)*B)^2)) :
    k < t * constant z f g d := by
  have h₁ : f/d ≤ f/c := div_le_div_of_nonneg_left hf hc h
  have h₂ : 0 < π := Real.pi_pos
  have h₃ : π*g ≤ (355/113)*B := mul_le_mul pi_upper.le hb hg.le (by norm_num)
  have h₄ : max (z-f/c) 0 ≤ max (z-f/d) 0 :=
    max_le_max (sub_le_sub_left h₁ z) le_rfl
  unfold constant
  refine hv.trans_le (mul_le_mul_of_nonneg_left ?_ ht)
  have h₅ : 0 ≤ max (z-f/c) 0 := le_max_right _ _
  exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)

theorem margin {z f u c d : ℝ} (hc : 0 < c) (h : c ≤ d) (hf : 0 ≤ f)
    (hv : ((355:ℝ)/113)^2 / (4*c^2) < z - f/c - u - 3*(13/100)) :
    π^2 / (4*d^2) < z - f/d - u - 3*(13/100) := by
  have h₁ : f/d ≤ f/c := div_le_div_of_nonneg_left hf hc h
  have h₂ : 0 < π := Real.pi_pos
  have h₃ := pi_upper.le
  have h₄ : π^2 / (4*d^2) ≤ ((355:ℝ)/113)^2 / (4*c^2) := by gcongr
  linarith

theorem arbitrary {d : ℝ} (h : 1.5768233968738 ≤ d) :
    π^2 / (4*d^2) < 20437/2000 - (210810589/22500000)/d -
      56011393153218089/19353600000000000 - 3*(13/100) := by
  apply margin (by norm_num) h (by norm_num)
  norm_num

theorem pbonus {d g : ℝ} (h : 1.5768233968738 ≤ d)
    (hg : 0 < g) (hb : g ≤ 1759689939185160397/860160000000000000) :
    1 < (8/17) * constant (16071799/10000) (647714110769/256000000) g d := by
  apply weaken (by norm_num) h (by norm_num) (by norm_num) hg hb
  norm_num [max_def]

theorem dm5 {d g : ℝ} (h : 1.3597 ≤ d)
    (hg : 0 < g) (hb : g ≤ 6641939605045853749/2488320000000000000) :
    1 < (1) * constant (28413/10000) (3625461/15500000) g d := by
  apply weaken (by norm_num) h (by norm_num) (by norm_num) hg hb
  norm_num [max_def]

theorem dm0 {d g : ℝ} (h : 1.4255 ≤ d)
    (hg : 0 < g) (hb : g ≤ 1592114183260501151/589824000000000000) :
    1 < (9/10) * constant (302307/100000) (1200689/2600000) g d := by
  apply weaken (by norm_num) h (by norm_num) (by norm_num) hg hb
  norm_num [max_def]

theorem dm1 {d g : ℝ} (h : 1.493 ≤ d)
    (hg : 0 < g) (hb : g ≤ 181574998718879437/65536000000000000) :
    1 < (4/5) * constant (17901/5000) (15732183/13000000) g d := by
  apply weaken (by norm_num) h (by norm_num) (by norm_num) hg hb
  norm_num [max_def]

theorem dm2 {d g : ℝ} (h : 1.524 ≤ d)
    (hg : 0 < g) (hb : g ≤ 2679151921799153/943718400000000) :
    1 < (3/4) * constant (84911/20000) (55805033/26000000) g d := by
  apply weaken (by norm_num) h (by norm_num) (by norm_num) hg hb
  norm_num [max_def]

theorem dm3 {d g : ℝ} (h : 1.565 ≤ d)
    (hg : 0 < g) (hb : g ≤ 892154028934686157/294912000000000000) :
    1 < (2/3) * constant (210277/25000) (1712342/203125) g d := by
  apply weaken (by norm_num) h (by norm_num) (by norm_num) hg hb
  norm_num [max_def]

theorem dm4 {d g : ℝ} (h : 1.5743 ≤ d)
    (hg : 0 < g) (hb : g ≤ 974202907784160269/294912000000000000) :
    1 < (3/5) * constant (484867/10000) (92460071/1300000) g d := by
  apply weaken (by norm_num) h (by norm_num) (by norm_num) hg hb
  norm_num [max_def]

theorem full {d g : ℝ} (h : 1.5768233968738 ≤ d)
    (hg : 0 < g) (hb : g ≤ 1759689939185160397/860160000000000000) :
    2.12505835 < (1) * constant (16071799/10000) (647714110769/256000000) g d := by
  apply weaken (by norm_num) h (by norm_num) (by norm_num) hg hb
  norm_num [max_def]

theorem half {d g : ℝ} (h : 1.5767723 ≤ d)
    (hg : 0 < g) (hb : g ≤ 1759689939185160397/860160000000000000) :
    1 < (1/2) * constant (16071799/10000) (647714110769/256000000) g d := by
  apply weaken (by norm_num) h (by norm_num) (by norm_num) hg hb
  norm_num [max_def]

end Diamond
end Reveal
