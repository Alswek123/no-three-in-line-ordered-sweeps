import Cubics
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

namespace Board

def poly (t : ℝ) := t^3 + 12*t^2 + 24*t - 18

structure Root where
  t : ℝ
  eq : poly t = 0
  lo : (L : ℝ) ≤ t * B
  hi : t * B ≤ H

theorem rootExists : Nonempty Root := by
  let a := (L:ℝ) / B
  let b := (H:ℝ) / B
  have hab : a ≤ b := by norm_num [a,b,H,L,B]
  have cp : Continuous poly := by unfold poly; fun_prop
  have ha : poly a ≤ 0 := by norm_num [poly,a,L,B]
  have hb : 0 ≤ poly b := by norm_num [poly,b,H,L,B]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab cp.continuousOn (show (0:ℝ) ∈ Set.Icc (poly a) (poly b) from ⟨ha,hb⟩)
  have hB : (0:ℝ) < B := by norm_num [B]
  exact ⟨⟨t,he,(div_le_iff₀ hB).mp ht.1,(le_div_iff₀ hB).mp ht.2⟩⟩

variable (r : Root)

def ev (a : Z) : ℝ := (a.x:ℝ) + a.y * r.t + a.z * r.t^2

@[simp] theorem ev_of (n : Int) : ev r (Z.of n) = (n:ℝ) := by simp [ev,Z.of]
@[simp] theorem ev_plus (a b : Z) : ev r (a.plus b) = ev r a + ev r b := by
  simp only [ev,Z.plus,Int.cast_add]
  ring
@[simp] theorem ev_neg (a : Z) : ev r a.neg = -ev r a := by
  simp only [ev,Z.neg,Int.cast_neg]
  ring
@[simp] theorem ev_sub (a b : Z) : ev r (a.sub b) = ev r a - ev r b := by
  simp [Z.sub,sub_eq_add_neg]
@[simp] theorem ev_mul (a b : Z) : ev r (a.mul b) = ev r a * ev r b := by
  have h := r.eq
  unfold poly at h
  simp only [ev,Z.mul,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  linear_combination (-(a.y:ℝ)*b.z-a.z*b.y-(a.z:ℝ)*b.z*(r.t-12))*h

theorem min_bound (x l y h : ℝ) (lo : l ≤ y) (hi : y ≤ h) :
    min (x*l) (x*h) ≤ x*y := by
  rcases le_total 0 x with hp|hn
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left lo hp)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi hn)

theorem lower_bound (a : Z) : (a.lower:ℝ) ≤ ev r a * B * B := by
  have hB : (0:ℝ) < B := by norm_num [B]
  have hl : (0:ℝ) ≤ L := by norm_num [L]
  have hp := hl.trans r.lo
  have y := min_bound a.y _ _ _ (mul_le_mul_of_nonneg_right r.lo hB.le)
    (mul_le_mul_of_nonneg_right r.hi hB.le)
  have z := min_bound a.z _ _ _ (mul_self_le_mul_self hl r.lo)
    (mul_self_le_mul_self hp r.hi)
  simp only [Z.lower,ev,Int.cast_add,Int.cast_min,Int.cast_mul]
  simp only [mul_assoc] at y z ⊢
  linarith only [y,z]

theorem ev_pos (a : Z) (h : 0 < a.lower) : 0 < ev r a := by
  have hh := lt_of_lt_of_le (show (0:ℝ) < a.lower by exact_mod_cast h) (lower_bound r a)
  have hB : (0:ℝ) < B := by norm_num [B]
  exact pos_of_mul_pos_left (pos_of_mul_pos_left hh hB.le) hB.le

theorem ev_nonneg (a : Z) (h : 0 ≤ a.lower) : 0 ≤ ev r a := by
  have hh := le_trans (show (0:ℝ) ≤ a.lower by exact_mod_cast h) (lower_bound r a)
  have hB : (0:ℝ) < B := by norm_num [B]
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hh hB) hB

end Board
