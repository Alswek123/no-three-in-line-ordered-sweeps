import Full

/-! The axial cost is convex. The diagonal cost becomes convex on adding the
square of the coordinate, before dividing both prices by Profile.target. -/

namespace Board.Profile
noncomputable section

def ramp (h x : ℝ) : ℝ := min (max x 0) h
def capSq (h x : ℝ) : ℝ := 2*ramp h x*x-ramp h x^2

theorem ramp_mem {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    0 ≤ ramp h x ∧ ramp h x ≤ h :=
  ⟨le_min (le_max_right _ _) hh,min_le_right _ _⟩

theorem tangent {h t : ℝ} (ht : 0 ≤ t) (he : t ≤ h) (x : ℝ) :
    2*t*x-t^2 ≤ capSq h x := by
  unfold capSq ramp
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx,min_eq_left (ht.trans he)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hx]
  rw [max_eq_left hx]
  rcases le_total x h with he'|he'
  · rw [min_eq_left he']
    nlinarith [sq_nonneg (t-x)]
  rw [min_eq_right he']
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr he'),sq_nonneg (t-h)]

theorem capSq_mid {h x y z : ℝ} (hh : 0 ≤ h) (s : 2*x ≤ y+z) :
    2*capSq h x ≤ capSq h y+capSq h z := by
  obtain ⟨a,b⟩ := ramp_mem hh x
  have v := tangent a b
  have u := mul_le_mul_of_nonneg_left s a
  change 2*(2*ramp h x*x-ramp h x^2) ≤ _
  linarith only [u,v y,v z]

theorem hinge_mid {x y z : ℝ} (s : 2*x ≤ y+z) (a : ℝ) :
    2*max (x-a) 0 ≤ max (y-a) 0 + max (z-a) 0 := by
  rcases max_choice (x-a) 0 with hx|hx <;> rw [hx]
  · linarith only [s,le_max_left (y-a) 0,le_max_left (z-a) 0]
  · linarith only [le_max_right (y-a) 0,le_max_right (z-a) 0]

theorem max_mid {a b c x y z : ℝ} (s : 2*a ≤ b+c) (t : 2*x ≤ y+z) :
    2*max a x ≤ max b y + max c z := by
  rcases max_choice a x with h|h <;> rw [h]
  · exact s.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact t.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem abs_mid (x y : ℝ) : 2*|x| ≤ |x+y|+|x-y| := by
  have h := abs_add_le (x+y) (x-y)
  rwa [show x+y+(x-y)=2*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h

variable (u : Profile)

def contParabola (t : ℝ) :=
  u.lineP u.d+(1-u.d)^2 +
  u.j*(max (t-(1-u.d)) 0+max (t-(1-u.c)) 0) +
  capSq (u.d-u.c) (t-(1-u.d))

theorem parabola (t : ℝ) :
    u.priceP (1-t)+t^2 = max (t^2) (u.contParabola t) := by
  have cd := u.cd
  have E (x : ℝ) : max (0:ℝ) x + t^2 = max (t^2) (x+t^2) := by
    rw [← max_add_add_right,zero_add]
  rcases le_total t (1-u.d) with a|a
  · rw [u.right _ (by linarith),u.rp,E]
    unfold contParabola capSq ramp
    rw [max_eq_right (sub_nonpos.mpr a),max_eq_right (show t-(1-u.c) ≤ 0 by linarith),
       min_eq_left (sub_nonneg.mpr cd)]
    congr 1
    ring
  rcases le_total t (1-u.c) with b|b
  · have z := u.middleP (1-t) (by linarith) (by linarith)
    have n := u.posP (1-t)
    rw [z] at n
    rw [z,← max_eq_right n,E]
    unfold contParabola capSq ramp
    rw [max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr b),
        min_eq_left (show t-(1-u.d) ≤ u.d-u.c by linarith)]
    unfold lineP j d
    congr 1
    ring
  rw [u.left _ (by linarith),E]
  unfold contParabola capSq ramp
  rw [max_eq_left (sub_nonneg.mpr a),max_eq_left (sub_nonneg.mpr b),
      min_eq_right (show u.d-u.c ≤ t-(1-u.d) by linarith)]
  unfold leftP lineP j c d
  congr 1
  ring

theorem p_mid (x y : ℝ) :
    2*u.priceP (1-|x|) ≤ u.priceP (1-|x+y|)+u.priceP (1-|x-y|)+2*y^2 := by
  have h := abs_mid x y
  have b : 2*u.contParabola |x| ≤ u.contParabola |x+y|+u.contParabola |x-y| := by
    have m := add_le_add (hinge_mid h (1-u.d)) (hinge_mid h (1-u.c))
    have t := mul_le_mul_of_nonneg_left m
      (show 0 ≤ u.j by unfold j; linarith [u.bh.2,u.bl.2])
    have v := capSq_mid (sub_nonneg.mpr u.cd)
      (show 2*(|x|-(1-u.d)) ≤ |x+y|-(1-u.d)+(|x-y|-(1-u.d)) by linarith only [h])
    unfold contParabola
    linarith only [t,v]
  have a : 2*|x|^2 ≤ |x+y|^2+|x-y|^2 := by
    simp only [sq_abs]
    nlinarith [sq_nonneg y]
  have v := max_mid a b
  rw [← u.parabola,← u.parabola,← u.parabola,sq_abs,sq_abs,sq_abs] at v
  linarith only [v,sq_nonneg y]

theorem q_mid (x y : ℝ) :
    2*u.priceQ (1-|x|) ≤ u.priceQ (1-|x+y|)+u.priceQ (1-|x-y|) := by
  have h := abs_mid x y
  unfold priceQ
  apply max_mid
  · apply max_mid (by norm_num)
    unfold lineQ
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr u.pl.le)]
  have step (z : ℝ) : min (1-z) u.l-u.l = -max (z-(1-u.l)) 0 := by
    rcases le_total z (1-u.l) with a|a
    · rw [min_eq_right (by linarith),max_eq_right (by linarith)]; ring
    rw [min_eq_left (by linarith),max_eq_left (by linarith)]; ring
  unfold rawQ
  simp only [step,neg_sq]
  have s := hinge_mid h (1-u.l)
  have a0 := le_max_right (|x|-(1-u.l)) 0
  generalize max (|x|-(1-u.l)) 0 = a at *
  generalize max (|x+y|-(1-u.l)) 0 = b at *
  generalize max (|x-y|-(1-u.l)) 0 = c at *

  nlinarith only [sq_nonneg (b-c),pow_le_pow_left₀ (by linarith : 0 ≤ 2*a) s 2]

end
end Board.Profile
