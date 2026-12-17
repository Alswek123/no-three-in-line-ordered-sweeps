import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Balance
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

/-- Two outcomes with probability p of success. -/
def avg (p f s : ℚ) := (1-p)*f + p*s

/-- Product of b active multiplier pairs. Inactive factors are excluded. -/
inductive Factors (p : ℚ) : ℕ → ℚ → ℚ → Prop
| nil : Factors p 0 1 1
| cons {b : ℕ} {f s x y : ℚ} (old : Factors p b f s)
    (h : 0 ≤ y) (l : y ≤ 1) (u : 1 ≤ x) (mean : avg p x y = 1) :
    Factors p (b+1) (x*f) (y*s)

theorem multiplier {p a : ℚ} (hp : 0 ≤ p) (h1 : p < 1)
    (ha : 0 ≤ a) (hu : a ≤ 1) :
    0 ≤ (1-a)/(1-a*p) ∧ (1-a)/(1-a*p) ≤ 1 ∧
      1 ≤ 1/(1-a*p) ∧ avg p (1/(1-a*p)) ((1-a)/(1-a*p)) = 1 := by
  have e : 0 < 1-a*p := by nlinarith
  refine ⟨div_nonneg (by linarith) e.le, (div_le_iff₀ e).mpr ?_,
    (le_div_iff₀ e).mpr ?_, ?_⟩
  · nlinarith
  · nlinarith
  · unfold avg
    field_simp
    ring

theorem cov_step {p x y f s : ℚ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (hxy : y ≤ x) (hfs : s ≤ f) :
    avg p x y * avg p f s ≤ avg p (x*f) (y*s) := by
  have h := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr h1))
    (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hfs))
  unfold avg
  linarith only [h]

variable {p f s : ℚ} {b : ℕ}

theorem product_law (hp : 0 ≤ p) (h1 : p ≤ 1) (h : Factors p b f s) :
    0 ≤ s ∧ s ≤ 1 ∧ 1 ≤ f ∧ 1 ≤ avg p f s ∧ (1-p)^b*f ≤ 1 ∧
      (b = 0 → f = 1 ∧ s = 1) ∧ (b ≤ 1 → avg p f s = 1) := by
  induction h with
  | nil => simp [avg]
  | @cons b f s x y old hy hl hu hm ih =>
    obtain ⟨s0,s1,f1,hlo,hi,empty,_⟩ := ih
    have yn : (1-p)*x ≤ 1 := by
      unfold avg at hm
      linarith [mul_nonneg hp hy]
    have yn0 : 0 ≤ (1-p)*x := mul_nonneg (by linarith) (by linarith)
    refine ⟨mul_nonneg hy s0,?_,?_,?_,?_,by simp,?_⟩
    · simpa using mul_le_mul hl s1 s0 (by norm_num : (0:ℚ) ≤ 1)
    · simpa using mul_le_mul hu f1 (by norm_num : (0:ℚ) ≤ 1) (by linarith : 0 ≤ x)
    · have e := cov_step hp h1 (hl.trans hu) (s1.trans f1)
      rw [hm,one_mul] at e
      exact hlo.trans e
    · rw [pow_succ]
      calc
        _ = ((1-p)^b*f)*((1-p)*x) := by ring
        _ ≤ 1*1 := mul_le_mul hi yn yn0 (by norm_num)
        _ = _ := one_mul _
    · intro hb
      obtain ⟨ef,es⟩ := empty (by omega)
      rw [ef,es,mul_one,mul_one,hm]

/-- One discount (1-p)^2 per unordered pair of active factors. -/
theorem pair_discount (hp : 0 ≤ p) (h1 : p ≤ 1) (h : Factors p b f s) :
    (1-p)^(b*(b-1))*avg p f s ≤ 1 := by
  obtain ⟨_,s1,f1,hlo,hi,_,one⟩ := product_law hp h1 h
  have h0 : 0 ≤ 1-p := by linarith
  have le1 : 1-p ≤ 1 := by linarith
  by_cases hb : b ≤ 1
  · rw [one hb,mul_one]
    exact pow_le_one₀ h0 le1
  have card : b ≤ b*(b-1) := by
    simpa using Nat.mul_le_mul_left b (by omega : 1 ≤ b-1)
  have e : avg p f s ≤ f := by
    unfold avg
    nlinarith
  exact (mul_le_mul (pow_le_pow_of_le_one h0 le1 card) e
    (by linarith) (pow_nonneg h0 _)).trans hi

/-- At a paid selection, only the success branch contributes. -/
theorem paid_trial (hp : 0 < p) (h1 : p ≤ 1) (h : Factors p b f s) :
    avg p 0 (s/p) ≤ 1 := by
  unfold avg
  rw [mul_zero,zero_add,mul_div_cancel₀ _ hp.ne']
  exact (product_law hp.le h1 h).2.1

theorem choose_branch (hp : 0 ≤ p) (h1 : p < 1) {c : ℚ}
    (hc : avg p f s ≤ c) :
    f ≤ c ∨ (0 < p ∧ s ≤ c) := by
  unfold avg at hc
  by_cases h : f ≤ c
  · exact Or.inl h
  have h' := mul_pos (sub_pos.mpr h1) (sub_pos.mpr (lt_of_not_ge h))
  right
  by_cases z : p = 0
  · subst p
    simp at hc
    contradiction
  refine ⟨lt_of_le_of_ne hp (Ne.symm z),?_⟩
  by_contra! e
  linarith [mul_nonneg hp (sub_nonneg.mpr e.le)]

/-- The low-direction product is valid even under a single marked weight. -/
theorem tilted_coin (hp : 0 ≤ p) (hm : avg p f s = 1)
    (hs : s ≤ 1) {t : ℚ} (ht : 0 ≤ t) :
    avg p (f/(1+p*t)) (s*(1+t)/(1+p*t)) ≤ 1 := by
  have he : 0 < 1+p*t := by linarith [mul_nonneg hp ht]
  unfold avg at *
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply (div_le_iff₀ he).mpr
  linarith [mul_nonneg (mul_nonneg hp ht) (sub_nonneg.mpr hs)]

/-- The rounded indicator substitution restores the conditional mean. -/
theorem rounded_restore {w z : ℚ} (hp : 0 < p) :
    avg p 0 (w/p*z) = w*z := by
  unfold avg
  rw [mul_zero,zero_add,← mul_assoc,mul_div_cancel₀ _ hp.ne']

end Balance
