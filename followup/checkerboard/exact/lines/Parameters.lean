import LineProjection
import Mathlib.Analysis.SpecialFunctions.Integrals
namespace Board
noncomputable section

def span (l h : ℝ) (f : ℝ → ℝ) := ∫ x in l..h, f x

variable (r : Root)
def m := 1/(A r+4*gap r+2)
def p := A r*m r
def h := 2*gap r*m r
def c := p r + m r
def d := 1 - m r
def e := p r - h r/2
def f := p r + h r/2
def g := p r + G r * m r
def alpha := 2 - 2*p r
def cubic (x : ℝ) := 401*x^3-1744*x^2+2240*x-768

theorem denom_pos : 0 < A r+4*gap r+2 := by
  obtain ⟨a,b,_⟩ := coeffs r
  linarith

theorem mpos : 0 < m r := one_div_pos.mpr (denom_pos r)
theorem hpos : 0 < h r := mul_pos (mul_pos (by norm_num) (coeffs r).1) (mpos r)
theorem ppos : 0 < p r := by
  obtain ⟨a,b,_⟩ := coeffs r
  exact mul_pos (lt_trans a b) (mpos r)

theorem mass_balance : 2*m r + 2*h r + p r = 1 := by
  have h₀ := (denom_pos r).ne'
  unfold h p m
  field_simp
  ring

theorem alpha_total : 4*(m r + h r) = alpha r := by
  unfold alpha
  linarith [mass_balance r]

theorem c_d : d r = c r + 2*h r := by
  unfold d c
  linarith [mass_balance r]

theorem support_high : g r ≤ 1-2*h r := by
  have a := (coeffs r).2.2.2.2
  unfold g
  linarith [mass_balance r,mul_lt_mul_of_pos_right a (mpos r)]

theorem alpha_mul : alpha r * (A r+4*gap r+2) = 8*gap r+4 := by
  have h₀ := (denom_pos r).ne'
  unfold alpha p m
  field_simp
  ring

theorem alpha_range :
    1.5768233968738 < alpha r ∧ alpha r < 1.5768233968739 := by
  have a := r.lo
  have b := r.hi
  norm_num [B,H,L] at a b
  have i : 0.576092348505451847 ≤ r.t := by linarith
  have j : r.t ≤ 0.576092348505451848 := by linarith
  have lo := mul_self_le_mul_self (by norm_num) i
  have hi := mul_self_le_mul_self (by linarith : 0 ≤ r.t) j
  constructor <;> apply lt_of_mul_lt_mul_right _ (denom_pos r).le <;> rw [alpha_mul] <;>
    unfold A gap <;> linarith only [lo,hi,i,j]

theorem alpha_cubic : cubic (alpha r) = 0 := by
  have hp := r.eq
  unfold poly at hp
  let D := A r+4*gap r+2
  have hd : D ≠ 0 := (denom_pos r).ne'
  apply mul_right_cancel₀ (pow_ne_zero 3 hd)
  rw [zero_mul]
  calc
    cubic (alpha r)* D^3 =
        401*(alpha r*D)^3-1744*(alpha r*D)^2*D+2240*(alpha r*D)*D^2-768*D^3 := by
      unfold cubic
      ring
    _ = 0 := by
      unfold D
      rw [alpha_mul]
      unfold A gap
      linear_combination (-32*(r.t^3 - 19*r.t^2 - 189*r.t - 177)/243)*hp

end
end Board
