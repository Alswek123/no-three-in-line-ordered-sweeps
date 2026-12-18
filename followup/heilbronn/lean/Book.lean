import MomBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Prod


namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A row is filled exactly once, at the site's own trial. -/
structure Book (V : Type) where
  used : Finset V
  pay : V → ℝ
  hit : V → Bool
  aim : V → V → Prop

def zeroBook : Book V := ⟨∅, fun _ => 0, fun _ => false, fun _ _ => False⟩

def fee (p : ℝ) := -Real.log (1-p)

lemma exp_fee {p : ℝ} (hp : p < 1) : Real.exp (fee p) = (1-p)⁻¹ := by
  rw [fee, Real.exp_neg, Real.exp_log (sub_pos.mpr hp)]

lemma fee_bounds {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/20) :
    p ≤ fee p ∧ fee p ≤ (11/10)*p := by
  have h : 0 < 1-p := by linarith
  have a := Real.log_le_sub_one_of_pos h
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at b
  refine ⟨by unfold fee; linarith, b.trans ?_⟩
  rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ h]
  nlinarith

@[simp] lemma fee_zero : fee 0 = 0 := by simp [fee]

namespace Book

def X (s : Book V) (i : V) : ℝ := if s.hit i then 1 else 0

def A (s : Book V) (v : V) (O : Finset V) (i : V) := s.aim i v ∧ i ∉ O

def weight (s : Book V) (m : ℝ) (v : V) (O : Finset V) : ℝ :=
  m * ∏ i ∈ s.used, if s.A v O i then
      (if s.hit i then 0 else Real.exp (fee (s.pay i))) else 1

def q (s : Book V) (m : ℝ) (v : V) := s.weight m v ∅

def joint (s : Book V) (v w : V) (O R : Finset V) : ℝ :=
  ∑ i ∈ s.used, if s.A v O i ∧ s.A w R i then fee (s.pay i) else 0

def put (s : Book V) (i : V) (p : ℝ) (a : V → Prop) (b : Bool) : Book V :=
  ⟨insert i s.used, Function.update s.pay i p, Function.update s.hit i b,
   Function.update s.aim i a⟩

def fac (p : ℝ) (b : Bool) (c : Prop) : ℝ :=
  if c then (if b then 0 else Real.exp (fee p)) else 1

omit [Fintype V] [DecidableEq V] in
lemma weight_nonneg {m : ℝ} (hm : 0 ≤ m) (s : Book V) (v : V) (O : Finset V) :
    0 ≤ s.weight m v O := by
  refine mul_nonneg hm (prod_nonneg ?_)
  intro i _
  split
  · split <;> positivity
  · norm_num

omit [Fintype V] in
lemma put_weight {s : Book V} {i : V} (hi : i ∉ s.used) (m p : ℝ) (a : V → Prop)
    (b : Bool) (v : V) (O : Finset V) :
    (s.put i p a b).weight m v O = s.weight m v O * fac p b (a v ∧ i ∉ O) := by
  unfold weight
  simp only [put, A, prod_insert hi, Function.update_self]
  rw [← mul_assoc, mul_right_comm]
  congr 2
  apply prod_congr rfl
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  simp only [Function.update_of_ne h]
  congr 1

omit [Fintype V] in
lemma put_joint {s : Book V} {i : V} (hi : i ∉ s.used) (p : ℝ) (a : V → Prop)
    (b : Bool) (v w : V) (O R : Finset V) :
    (s.put i p a b).joint v w O R = s.joint v w O R +
      (if (a v ∧ i ∉ O) ∧ (a w ∧ i ∉ R) then fee p else 0) := by
  unfold joint
  simp only [put, A, sum_insert hi, Function.update_self]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  simp only [Function.update_of_ne h]
  congr 1

omit [Fintype V] [DecidableEq V] in
lemma weight_le_exp {s : Book V} {m : ℝ} (hm : 0 ≤ m) (v : V) (O : Finset V) :
    s.weight m v O ≤ m * Real.exp (∑ i ∈ s.used, if s.A v O i then fee (s.pay i) else 0) := by
  rw [Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ hm
  apply prod_le_prod
  · intro i _
    split
    · split <;> positivity
    · norm_num
  · intro i _
    split
    · split <;> first | positivity | exact le_rfl
    · simp

end Book

end
end Heil
