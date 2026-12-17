import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Primitive integer vectors with a small determinant. The extra counter in
the injection replaces a division by the shorter height. -/

abbrev Vec := ℤ × ℤ

def height (v : Vec) := max v.1.natAbs v.2.natAbs
def det (v w : Vec) := v.1*w.2 - v.2*w.1
def apart (v w : Vec) := (det v w).natAbs + 1
def primitive (v : Vec) := IsCoprime v.1 v.2

theorem apart_swap (v w : Vec) : apart v w = apart w v := by
  have t : det v w = -det w v := by unfold det; ring
  rw [apart, apart, t, Int.natAbs_neg]

def box (H : ℕ) : Finset Vec :=
  let I := Ico (-(2:ℤ)*H) (2*H)
  I ×ˢ I

theorem box_card (H : ℕ) : (box H).card = 16*H*H := by
  have q : (2*(H:ℤ) - -2*H).toNat = 4*H := by omega
  unfold box
  simp only [card_product, Int.card_Ico, q]
  ring

theorem box_iff {H : ℕ} {v : Vec} : v ∈ box H ↔
    (-2*(H:ℤ) ≤ v.1 ∧ v.1 < 2*H) ∧ (-2*(H:ℤ) ≤ v.2 ∧ v.2 < 2*H) := by
  simp only [box, mem_product, mem_Ico]

def couples (H K A : ℕ) : Finset (Vec × Vec) :=
  ((box H) ×ˢ (box K)).filter fun p =>
    primitive p.1 ∧ primitive p.2 ∧ H ≤ height p.1 ∧ K ≤ height p.2 ∧
      apart p.1 p.2 ≤ A

theorem couples_iff {v w : Vec} {H K A : ℕ} : (v,w) ∈ couples H K A ↔
    (v ∈ box H ∧ w ∈ box K) ∧ primitive v ∧ primitive w ∧
    H ≤ height v ∧ K ≤ height w ∧ apart v w ≤ A := by
  simp only [couples, mem_filter, mem_product]

theorem couples_mem {v w : Vec} {H K A : ℕ}
    (pv : primitive v) (pw : primitive w) (hv : H ≤ height v) (hv' : height v < 2*H)
    (hw : K ≤ height w) (hw' : height w < 2*K) (ha : apart v w ≤ A) :
    (v,w) ∈ couples H K A := by
  rw [couples_iff, box_iff, box_iff]
  unfold height at hv' hw'
  exact ⟨by omega, pv, pw, hv, hw, ha⟩

private theorem tiny {x y : ℤ} (h : x ∣ y) (l : y.natAbs < x.natAbs) : y = 0 := by
  obtain ⟨s,rfl⟩ := h
  by_cases z : s = 0
  · simp [z]
  rw [Int.natAbs_mul] at l
  have a : 1 ≤ s.natAbs := by omega
  exact False.elim (not_le_of_gt l (Nat.le_mul_of_pos_right _ a))

def focus (v w : Vec) : ℤ := if v.2.natAbs ≤ v.1.natAbs then w.1 else w.2

theorem count_inj {H : ℕ} (hp : 0 < H) {v w z : Vec}
    (hv : primitive v) (hg : H ≤ height v)
    {i j : ℕ} (hi : i < H) (hj : j < H)
    (ha : focus v w + i = focus v z + j) (hb : det v w = det v z) :
    w = z ∧ i = j := by
  unfold det at hb
  have e : v.1 * (w.2-z.2) = v.2 * (w.1-z.1) := by linear_combination hb
  unfold primitive at hv
  unfold focus at ha
  unfold height at hg
  split at ha
  · have d : v.1 ∣ v.2 * (w.1-z.1) := ⟨_,e.symm⟩
    have p := tiny (hv.dvd_of_dvd_mul_left d) (by omega)
    have q : v.1 * (w.2-z.2) = 0 := by rw [e, p, mul_zero]
    have s := (mul_eq_zero.mp q).resolve_left (by omega)
    exact ⟨Prod.ext (by omega) (by omega), by omega⟩
  · have d : v.2 ∣ v.1 * (w.2-z.2) := ⟨_,e⟩
    have p := tiny (hv.symm.dvd_of_dvd_mul_left d) (by omega)
    have q : v.2 * (w.1-z.1) = 0 := by rw [← e,p,mul_zero]
    have s := (mul_eq_zero.mp q).resolve_left (by omega)
    exact ⟨Prod.ext (by omega) (by omega), by omega⟩

end Separation
