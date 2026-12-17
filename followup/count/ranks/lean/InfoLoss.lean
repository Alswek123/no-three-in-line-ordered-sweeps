import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
open Finset
noncomputable section
namespace Reveal


/-- Relative entropy with the linear correction kept inside each summand. -/
def fee (p q : ℝ) : ℝ := p - q + q * (Real.log q - Real.log p)

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (Real.log y - Real.log x) ≤ y - x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  calc
    _ ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h hx.le
    _ = _ := by field_simp

theorem fee_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p = 0 → q = 0) :
    0 ≤ fee p q := by
  rcases hq.eq_or_lt with hz | h
  · simpa [fee, ← hz] using hp
  have ph : 0 < p := hp.lt_of_ne (fun e => h.ne' (hs e.symm))
  unfold fee
  linarith [log_tangent h ph]

theorem fee_half {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 2*q ≤ p) :
    p ≤ 12 * fee p q := by
  rcases hq.eq_or_lt with hz | hq'
  · rw [← hz]
    simp only [fee, sub_zero, zero_mul, add_zero]
    linarith
  have hp' : 0 < p := by linarith
  have he := log_tangent hq' (show 0 < (3:ℝ)/4 * p by positivity)
  rw [Real.log_mul (by norm_num) hp'.ne'] at he
  have hl : -(1:ℝ)/3 ≤ Real.log (3/4) := by
    have ha := log_tangent (show (0:ℝ) < 3/4 by norm_num) (show (0:ℝ) < 1 by norm_num)
    rw [Real.log_one] at ha
    linarith
  unfold fee
  linarith [mul_le_mul_of_nonneg_left hl hq]

@[simp] theorem fee_zero (p : ℝ) : fee p 0 = p := by simp [fee]

variable {V : Type} [Fintype V]

def entropy (p : V → ℝ) : ℝ := ∑ x, -(p x * Real.log (p x))

def bill (p : V → ℝ) (q : V → V → ℝ) (x y : V) : ℝ :=
  p x * fee (p y) (q x y)

structure PairLaw (p : V → ℝ) (q : V → V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  unit : ∑ x, p x = 1
  nn : ∀ x y, 0 ≤ q x y
  row : ∀ x, 0 < p x → ∑ y, q x y = 1
  sym : ∀ x y, p x * q x y = p y * q y x

variable {p : V → ℝ} {q : V → V → ℝ}

theorem PairLaw.cost (h : PairLaw p q) (x y : V) : 0 ≤ bill p q x y := by
  unfold bill
  rcases (h.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul]
  refine mul_nonneg hx.le (fee_nonneg (h.nonneg y) (h.nn x y) ?_)
  intro hy
  have hh := h.sym x y
  rw [hy, zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hx.ne'

theorem PairLaw.marginal (h : PairLaw p q) (y : V) : ∑ x, p x * q x y = p y := by
  simp_rw [fun x => h.sym x y]
  rw [← mul_sum]
  rcases (h.nonneg y).eq_or_lt with hy | hy
  · rw [← hy, zero_mul]
  · rw [h.row y hy, mul_one]

theorem PairLaw.identity (h : PairLaw p q) :
    entropy p - ∑ x, p x * entropy (q x) = ∑ x, ∑ y, bill p q x y := by
  have he : entropy p = ∑ x, ∑ y, p x * -(q x y * Real.log (p y)) := by
    rw [sum_comm]
    unfold entropy
    refine sum_congr rfl fun y _ => ?_
    simp_rw [mul_neg, ← mul_assoc, sum_neg_distrib, ← sum_mul, h.marginal]
  rw [he, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold bill fee entropy
  rw [← mul_sum, ← mul_sub, ← mul_sum]
  rcases (h.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  congr 1
  rw [sum_add_distrib, sum_sub_distrib, h.unit, h.row x hx, sub_self, zero_add,
    ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  ring

def light (p : V → ℝ) (t : ℝ) : Finset V := univ.filter fun x => p x ≤ t
def smallMass (p : V → ℝ) (t : ℝ) : ℝ := ∑ x ∈ light p t, p x

theorem entropy_le_two (hn : ∀ x, 0 ≤ p x) (hu : ∑ x, p x = 1)
    {D t : ℝ} (hd : 0 < D) (ht : 0 < t) :
    entropy p ≤ (Fintype.card V : ℝ) * D - Real.log t +
      (Real.log t - Real.log D) * smallMass p t := by
  let a (x : V) := if p x ≤ t then p x else 0
  have e : smallMass p t = ∑ x, a x := by rw [smallMass, light, sum_filter]
  have h (x : V) : -(p x * Real.log (p x)) ≤
      D - Real.log t * p x + (Real.log t - Real.log D) * a x := by
    unfold a
    split
    next hx =>
      rcases (hn x).eq_or_lt with hz | hz
      · rw [← hz]
        simpa using hd.le
      linarith [log_tangent hz hd]
    next hx =>
      have ht' := (not_le.mp hx).le
      have hh := Real.log_le_log ht ht'
      linarith [mul_le_mul_of_nonneg_right hh (hn x)]
  have v := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hu, mul_one,
    sum_const, card_univ, nsmul_eq_mul] at v
  rw [e]
  exact v

theorem entropy_le_one (hn : ∀ x, 0 ≤ p x) (hu : ∑ x, p x = 1)
    {D : ℝ} (hd : 0 < D) :
    entropy p ≤ -Real.log D + (Fintype.card V : ℝ) * D - 1 := by
  have h (x : V) : -(p x * Real.log (p x)) ≤
      -Real.log D * p x + D - p x := by
    rcases (hn x).eq_or_lt with hz | hz
    · rw [← hz]
      simpa using hd.le
    linarith [log_tangent hz hd]
  have v := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hu, mul_one,
    sum_const, card_univ, nsmul_eq_mul] at v
  exact v

end Reveal
