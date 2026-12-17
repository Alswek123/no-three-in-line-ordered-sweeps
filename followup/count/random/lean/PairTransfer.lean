import InfoLoss

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

/-! Transfer a bounded pair statistic from the true next pair to
independent predictions. All costs below use natural logarithms. -/
variable {p q η w M : ℝ}

theorem fee_dual (hp : 0 < p) (hq : 0 ≤ q) {u : ℝ} (hu : 0 < u) :
    p*(1-u)+q*Real.log u ≤ fee p q := by
  have h := fee_nonneg (mul_pos hu hp).le hq
    (fun h0 => False.elim ((mul_pos hu hp).ne' h0))
  unfold fee at h ⊢
  rw [Real.log_mul hu.ne' hp.ne'] at h
  linarith only [h]

theorem dropped (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 < η) (hb : η ≤ 1/2)
    (hx : q ≤ (1-η)*p) :
    η^2 * p ≤ 4 * fee p q := by
  rcases hp.eq_or_lt with hz|h
  · have e : q = 0 := by rw [← hz] at hx; linarith
    rw [e,fee_zero,← hz]
    simp
  have a : 0 < 1-η/2 := by linarith
  have b := log_tangent a (show (0:ℝ) < 1 by norm_num)
  rw [Real.log_one] at b
  have c := fee_dual h hq a
  have d := mul_le_mul_of_nonneg_left c a.le
  have f := fee_nonneg hp hq (fun e => False.elim (h.ne' e))
  linarith only [d,mul_le_mul_of_nonneg_left b hq,
    mul_le_mul_of_nonneg_left hx he.le,mul_nonneg he.le f]

theorem inflated (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p = 0 → q = 0)
    (he : 0 < η) (hb : η ≤ 1/2) (hx : 2*p ≤ q) :
    η^2 * p ≤ 4 * fee p q := by
  rcases hp.eq_or_lt with hz|h
  · rw [hs hz.symm,fee_zero,← hz]
    simp
  have a := fee_dual h hq (show (0:ℝ) < 3/2 by norm_num)
  have b := log_tangent (show (0:ℝ) < 3/2 by norm_num) (show (0:ℝ) < 1 by norm_num)
  rw [Real.log_one] at b
  have c : η^2 ≤ 1/4 := by nlinarith
  linarith only [a,mul_le_mul_of_nonneg_left b hq,mul_le_mul_of_nonneg_right c hp,hx,hp]

theorem pair_scalar (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p = 0 → q = 0)
    (he : 0 < η) (hb : η ≤ 1/2) (hw : 0 ≤ w) (hm : w ≤ M) :
    η^2 * (1-η) * (p*w) ≤ η^2 * (q*w) + (4*M) * fee p q := by
  have a := fee_nonneg hp hq hs
  rcases le_total q ((1-η)*p) with h|h
  · have b := mul_le_mul_of_nonneg_right (dropped hp hq he hb h) hw
    linarith only [b,mul_le_mul_of_nonneg_right hm a,
      show 0 ≤ η^2*(q*w) by positivity,show 0 ≤ η^3*p*w by positivity]
  · have hM := hw.trans hm
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ η^2*w by positivity),
      show 0 ≤ 4*M*fee p q by positivity]

variable {V : Type} [Fintype V] {a : V → ℝ} {b : V → V → ℝ}

/-- A denominator-free form of (9), with a slightly smaller error term.
The true ordered pair has mass a x * b x y. -/
theorem transfer (h : PairLaw a b) (he : 0 < η) (hb : η ≤ 1/2)
    (W : V → V → ℝ) (hw : ∀ x y, 0 ≤ W x y) (hm : ∀ x y, W x y ≤ M) :
    η^2*(1-η)*(∑ x, ∑ y, a x * (a y * W x y)) ≤
      η^2*(∑ x, ∑ y, a x * (b x y * W x y)) +
      (4*M)*(entropy a - ∑ x, a x * entropy (b x)) := by
  rw [h.identity]
  have hh (x y : V) :
      η^2*(1-η)*(a x * (a y * W x y)) ≤
      η^2*(a x * (b x y * W x y))+(4*M)*bill a b x y := by
    unfold bill
    rcases (h.nonneg x).eq_or_lt with e|g
    · simp [← e]
    have hs (u : a y = 0) : b x y = 0 := by
      have v := h.sym x y
      rw [u,zero_mul] at v
      exact (mul_eq_zero.mp v).resolve_left g.ne'
    have z := pair_scalar (h.nonneg y) (h.nn x y) hs he hb (hw x y) (hm x y)
    linarith only [mul_le_mul_of_nonneg_left z g.le]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => hh x y

end Shuffle
end Reveal
