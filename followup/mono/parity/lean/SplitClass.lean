import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Pi.Bounds

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! Two congruence classes of a prescribed checkerboard colour. -/

abbrev Site := ℤ × ℤ

def colour (p : Site) := (p.1 + p.2) % 2
def tag (p : Site) := p.1 % 2

def move (p v : Site) (k : ℤ) : Site := (p.1+k*v.1, p.2+k*v.2)

theorem same_mixed (p v : Site) (k : ℤ) (hv : (v.1+v.2)%2 = 1) :
    colour (move p v k) = colour p ↔ k % 2 = 0 := by
  have e : p.1+k*v.1+(p.2+k*v.2) = p.1+p.2+k*(v.1+v.2) := by ring
  unfold colour move
  dsimp only
  rw [e, Int.add_emod (p.1+p.2), Int.mul_emod k, hv]
  omega

theorem tag_mixed (p v : Site) (k : ℤ) (hv : (v.1+v.2)%2 = 1)
    (hc : colour (move p v k) = colour p) : tag (move p v k) = tag p := by
  have hk := (same_mixed p v k hv).mp hc
  simp only [tag, move, Int.add_emod p.1, Int.mul_emod k, hk, zero_mul, Int.zero_emod,
    add_zero, Int.emod_emod]

theorem same_odd (p v : Site) (k : ℤ) (hv : v.1 % 2 = 1) (hw : v.2 % 2 = 1) :
    colour (move p v k) = colour p ∧ tag (move p v k) = (tag p + k) % 2 := by
  have e : p.1+k*v.1+(p.2+k*v.2) = p.1+p.2+k*(v.1+v.2) := by ring
  have z : (v.1+v.2)%2 = 0 := by omega
  unfold colour move tag
  dsimp only
  rw [e, Int.add_emod (p.1+p.2), Int.mul_emod k, z, Int.add_emod p.1 (k*v.1), Int.mul_emod k, hv]
  constructor <;> omega

theorem signs (a w : ℝ) (ha : 0 ≤ a) (hw : |w| ≤ 3/10) :
    0 ≤ a*(1/2+w) ∧ a*(1/2+w) ≤ 4/5*a ∧
    a*(1/2+w)+a*(1/2-w) = a := by
  obtain ⟨lo,hi⟩ := abs_le.mp hw
  exact ⟨mul_nonneg ha (by linarith), by nlinarith, by ring⟩

theorem tails (V b : ℝ) (h : V ≤ 15) (hb : 12 ≤ b) : (4/5*V)/b ≤ 1 := by
  rw [div_le_iff₀ (by linarith : 0 < b)]
  linarith

theorem family_share : (2/3:ℝ)*(1-7/40) = 11/20 := by norm_num

end Layers
end Reveal
