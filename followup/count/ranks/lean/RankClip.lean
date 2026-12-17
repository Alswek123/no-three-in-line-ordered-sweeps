import InfoLoss

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! A clipped entropy and its tangent at a parent mass. The
corresponding gap at a deleted atom is exactly its clipped mass. -/

def capSlope (c p : ℝ) : ℝ := max (Real.log c - Real.log p) 0
def cap (c p : ℝ) : ℝ := min p c + p * capSlope c p
def gap (c p q : ℝ) : ℝ := min p c + q * capSlope c p - cap c q

variable {p q c k : ℝ}

@[simp] theorem cap_zero (hc : 0 ≤ c) : cap c 0 = 0 := by
  simp [cap,min_eq_left hc]

theorem cap_small (hc : 0 < c) (hp : 0 ≤ p) (h : p ≤ c) :
    cap c p = p + p*(Real.log c - Real.log p) := by
  rcases hp.eq_or_lt with hz | h'
  · rw [← hz];simp [hc.le]
  simp [cap,capSlope,min_eq_left h,
    max_eq_left (sub_nonneg.mpr (Real.log_le_log h' h))]

theorem cap_large (hc : 0 < c) (hp : c ≤ p) :
    cap c p = c := by
  simp [cap,capSlope,min_eq_right hp,
    max_eq_right (sub_nonpos.mpr (Real.log_le_log hc hp))]

theorem cap_le (hc : 0 < c) (hp : 0 ≤ p) :
    cap c p ≤ c := by
  rcases le_total p c with h|h
  · rw [cap_small hc hp h]
    rcases hp.eq_or_lt with hz|h'
    · rw [← hz];simpa using hc.le
    linarith [log_tangent h' hc]
  · exact (cap_large hc h).le

theorem tangent (hc : 0 < c) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p = 0 → q = 0) : 0 ≤ gap c p q := by
  unfold gap
  rcases hq.eq_or_lt with hz|hqq
  · rw [← hz,cap_zero hc.le,zero_mul,add_zero,sub_zero]
    exact le_min hp hc.le
  have hpp : 0 < p := hp.lt_of_ne fun e => hqq.ne' (hs e.symm)
  rcases le_total c p with h|h
  · rw [min_eq_right h]
    have a : 0 ≤ capSlope c p := le_max_right _ _
    linarith [cap_le hc hq,mul_nonneg hq a]
  have sl : capSlope c p = Real.log c - Real.log p :=
    max_eq_left (sub_nonneg.mpr (Real.log_le_log hpp h))
  rw [min_eq_left h,sl]
  rcases le_total q c with e|e
  · rw [cap_small hc hq e]
    linarith only [log_tangent hqq hpp]
  rw [cap_large hc e]
  have u := mul_le_mul_of_nonneg_right e
    (sub_nonneg.mpr (Real.log_le_log hpp h))
  linarith only [u,log_tangent hc hpp]

@[simp] theorem deleted (hc : 0 ≤ c) : gap c p 0 = min p c := by
  simp [gap,hc]

theorem min_partner (hc : 0 ≤ c) (hl : 0 ≤ k) (hu : k ≤ 1)
    (hp : k*p ≤ q) : k * min p c ≤ min q c := by
  exact le_min ((mul_le_mul_of_nonneg_left (min_le_left p c) hl).trans hp)
    ((mul_le_mul_of_nonneg_left (min_le_right p c) hl).trans
      (mul_le_of_le_one_left hc hu))

end Ranked
end Reveal
