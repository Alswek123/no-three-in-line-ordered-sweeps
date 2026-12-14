import Bias

/-! The residue cost on a circle of circumference sep. -/
namespace Board.Profile
noncomputable section

variable (u : Profile)

def back := u.l-u.g
def notch := u.h/2
def shortFee (x : ℝ) := u.j*x-x^2
def longFee (x : ℝ) := u.j*x-(x^2+u.notch^2)/2
def fee (x : ℝ) := max (u.shortFee x) (u.longFee x)
def phase (x : ℝ) := x-⌊x/u.sep⌋*u.sep
def phi (x : ℝ) := u.fee (u.phase x)

theorem circle_pos : 0 < u.sep := by
  linarith [u.constants.1]

theorem notch_pos : 0 < u.notch := by
  unfold notch
  linarith [u.bh.1]

theorem back_pos : 0 < u.back := by
  unfold back
  linarith [u.bl.1,u.bg.2]

theorem sum_slopes : u.j+u.back=u.sep := by
  unfold j back sep
  ring

theorem notch_small : 2*u.notch ≤ u.sep := by
  unfold notch
  linarith [u.bh.2,u.constants.1]

theorem j_min {r : Root} (a : u.Exact r) : 2*u.notch ≤ u.j := by
  unfold notch j
  linarith [a.narrow.2,u.bh.2]

theorem end_value (a : u.balanced) : 2*u.j*u.sep = u.sep^2+u.notch^2 := by
  unfold balanced at a
  unfold j sep notch
  linear_combination a

theorem early {x : ℝ} (hx : 0 ≤ x) (h : x ≤ u.notch) : u.fee x = u.shortFee x := by
  apply max_eq_left
  unfold longFee shortFee
  linarith only [pow_le_pow_left₀ hx h 2]

theorem late {x : ℝ} (h : u.notch ≤ x) : u.fee x = u.longFee x := by
  apply max_eq_right
  unfold longFee shortFee
  linarith only [pow_le_pow_left₀ u.notch_pos.le h 2]

theorem start : u.fee 0 = 0 := by
  rw [u.early le_rfl u.notch_pos.le]
  simp [shortFee]

theorem finish (a : u.balanced) : u.fee u.sep = 0 := by
  rw [u.late (by linarith [u.notch_small,u.notch_pos])]
  unfold longFee
  linarith only [u.end_value a]

theorem phase_mem (x : ℝ) : 0 ≤ u.phase x ∧ u.phase x < u.sep := by
  unfold phase
  have a := (le_div_iff₀ u.circle_pos).mp (Int.floor_le (x/u.sep))
  have b := (div_lt_iff₀ u.circle_pos).mp (Int.lt_floor_add_one (x/u.sep))
  constructor <;> linarith

theorem repr (x : ℝ) : ∃ k : ℤ, x = u.phase x+k*u.sep :=
  ⟨⌊x/u.sep⌋,by unfold phase; ring⟩

theorem representative {x y : ℝ} (a : u.balanced) (k : ℤ)
    (eq : x=y+k*u.sep) (lo : 0 ≤ y) (hi : y ≤ u.sep) : u.phi x = u.fee y := by
  obtain ⟨i,ei⟩ := u.repr x
  obtain ⟨p,q⟩ := u.phase_mem x
  have t : (0:ℝ) ≤ ((i-k:ℤ):ℝ) ∧ ((i-k:ℤ):ℝ) ≤ 1 := by
    push_cast
    have m := u.circle_pos
    constructor
    · by_contra! h
      have d : (i:ℝ)+1 ≤ k := by
        have b : i < k := by exact_mod_cast (show (i:ℝ) < k by linarith)
        exact_mod_cast (show i+1 ≤ k by omega)
      linarith only [mul_le_mul_of_nonneg_right d m.le,eq,ei,lo,q]
    by_contra! h
    linarith only [mul_lt_mul_of_pos_right h m,eq,ei,hi,p]
  have d : (0:ℤ) ≤ i-k ∧ i-k ≤ 1 := by exact_mod_cast t
  unfold phi
  rcases (show i=k ∨ i=k+1 by omega) with h|h
  · subst i
    congr 1
    linarith only [eq,ei]
  subst i
  push_cast at ei
  rw [show u.phase x = 0 by linarith only [p,hi,ei,eq],
      show y = u.sep by linarith only [p,hi,ei,eq],u.start,u.finish a]

theorem phi_base (a : u.balanced) {x : ℝ} (hx : 0 ≤ x) (he : x ≤ u.sep) :
    u.phi x = u.fee x :=
  u.representative a 0 (by simp) hx he

theorem phi_zero (a : u.balanced) : u.phi 0 = 0 := by
  rw [u.phi_base a le_rfl u.circle_pos.le, u.start]

theorem phi_sep (a : u.balanced) : u.phi u.sep = 0 := by
  rw [u.phi_base a u.circle_pos.le le_rfl, u.finish a]

theorem positive_fee (a : u.balanced) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ u.sep) :
    0 ≤ u.fee x := by
  rcases le_total x u.notch with k|k
  · rw [u.early hx k]
    have jj : u.notch ≤ u.j := by
      have f := u.end_value a
      by_contra! ne
      linarith only [mul_lt_mul_of_pos_right ne u.circle_pos,f,sq_nonneg (u.sep-u.notch)]
    unfold shortFee
    linarith only [mul_le_mul_of_nonneg_right (k.trans jj) hx]
  rw [u.late k]
  have base := u.end_value a
  unfold longFee
  have j : 2*u.j ≤ u.sep+u.notch := by
    by_contra! h'
    linarith only [base,mul_lt_mul_of_pos_right h' u.circle_pos,
      mul_le_mul_of_nonneg_left (k.trans h) u.notch_pos.le]
  linarith only [base,mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ u.sep+x-2*u.j by linarith)]

theorem positive_phi (a : u.balanced) (x : ℝ) : 0 ≤ u.phi x :=
  u.positive_fee a (u.phase_mem x).1 (u.phase_mem x).2.le

theorem right_slope {x : ℝ} (h : 0 ≤ x) : u.phi x ≤ u.j*x := by
  have e : u.phase x ≤ x := sub_le_self _ (mul_nonneg
    (by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg h u.circle_pos.le)) u.circle_pos.le)
  have y := mul_le_mul_of_nonneg_left e u.pj.le
  apply max_le <;> simp only [shortFee, longFee] <;>
    linarith only [y,sq_nonneg (u.phase x),sq_nonneg u.notch]

theorem left_slope (a : u.balanced) {x : ℝ} (h : x ≤ 0) : u.phi x ≤ -u.back*x := by
  rcases eq_or_lt_of_le h with h|h
  · rw [h,u.phi_zero a,mul_zero]
  have k : ⌊x/u.sep⌋ ≤ -1 := by
    have ht : (⌊x/u.sep⌋:ℝ) < 0 := lt_of_le_of_lt (Int.floor_le _)
      (div_neg_of_neg_of_pos h u.circle_pos)
    have : ⌊x/u.sep⌋ < 0 := by exact_mod_cast ht
    omega
  have e : x+u.sep ≤ u.phase x := by
    unfold phase
    linarith only [mul_le_mul_of_nonneg_right
      (show (⌊x/u.sep⌋:ℝ) ≤ -1 by exact_mod_cast k) u.circle_pos.le]
  have b := mul_le_mul_of_nonneg_left e u.back_pos.le
  have eq := u.sum_slopes
  have z := u.end_value a
  have c : u.back*u.sep = (u.sep^2-u.notch^2)/2 := by
    linarith only [z,congrArg (fun r => r*u.sep) eq]
  have r := u.phase_mem x
  apply max_le
  · unfold shortFee
    linarith only [b,c,congrArg (fun r => r*u.phase x) eq,
      sq_nonneg (u.phase x-u.sep/2),
      pow_le_pow_left₀ (show 0 ≤ 2*u.notch by linarith [u.notch_pos]) u.notch_small 2,
      sq_nonneg u.notch]
  unfold longFee
  linarith only [b,c,congrArg (fun r => r*u.phase x) eq,sq_nonneg (u.phase x-u.sep)]

end
end Board.Profile
