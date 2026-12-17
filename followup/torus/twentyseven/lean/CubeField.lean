import TorBasic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

abbrev F := ZMod 3
abbrev J := Option F
abbrev V := F × F

theorem tri : ∀ a : F, a = 0 ∨ a = 1 ∨ a = -1 := by decide
@[simp] theorem three : (3 : F) = 0 := by decide
theorem pair : (2 : F) = -1 := by decide
theorem two_ne : (2 : F) ≠ 0 := by decide
theorem neg_ne : (1:F) ≠ -1 := by decide
theorem sq_one : ∀ x : F, x ≠ 0 → x^2 = 1 := by decide
theorem cubic : ∀ x : F, x^3 = x := by decide
theorem apart : ∀ a b c : F, a ≠ b → a ≠ c → b ≠ c → a + b + c = 0 := by decide
theorem spare : ∀ a b c x : F, a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c := by decide
theorem fCard : Fintype.card F = 3 := ZMod.card 3
theorem jCard : Fintype.card J = 4 := by simp [Fintype.card_option,fCard]
theorem fsum {α : Type} [AddCommMonoid α] (f : F → α) :
    ∑ i, f i = f 0 + f 1 + f (-1) := by
  have r : (univ : Finset F) = {0,1,-1} := by decide
  rw [r,sum_insert (by decide),sum_insert (by decide),sum_singleton,add_assoc]
theorem jsum {α : Type} [AddCommMonoid α] (f : J → α) :
    ∑ d, f d = f none + (f (some 0) + f (some 1) + f (some (-1))) := by
  rw [Fintype.sum_option,fsum]
def R (x : F) : ℤ := if x = -1 then -1 else x.val
@[simp] theorem r_cast (x : F) : ((R x : ℤ) : F) = x := by
  unfold R
  split
  · subst x
    simp
  · simp
@[simp] theorem r_zero : R 0 = 0 := by decide
@[simp] theorem r_one : R 1 = 1 := by decide
@[simp] theorem r_neg : ∀ x : F, R (-x) = - R x := by decide
@[simp] theorem r_mul : ∀ x y : F, R (x*y) = R x * R y := by decide

def tail (x : ℤ) : ℤ := (x - R x) / 3
def B (x : ℤ) : F := tail x

theorem split_low (x : ℤ) : R x + 3 * tail x = x := by
  have h : 3 ∣ x - R x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by simp)
  unfold tail
  omega
theorem split_mid (x : ℤ) : R x + 3 * R (B x) + 9 * tail (tail x) = x := by
  have h := split_low x
  have k := split_low (tail x)
  unfold B
  omega
@[simp] theorem tail_step (x y : ℤ) : tail (x + 3*y) = tail x + y := by
  have a : ((↑(x + 3*y) : F)) = (x : F) := by simp
  have h := split_low (x+3*y)
  rw [a] at h
  have k := split_low x
  omega
@[simp] theorem tail_rep (a : F) : tail (R a) = 0 := by simp [tail]
@[simp] theorem b_step (x y : ℤ) : B (x + 3*y) = B x + y := by simp [B]
@[simp] theorem b_rep (a : F) : B (R a) = 0 := by simp [B]
theorem b_sub (x y : ℤ) : B (x - 3*y) = B x - y := by
  simpa only [mul_neg,Int.cast_neg,← sub_eq_add_neg] using b_step x (-y)
theorem b_sub_eq {x y : ℤ} (h : (x:F) = y) : B (x-y) = B x - B y := by
  have k : x-y = 0+3*(tail x-tail y) := by
    have a := split_low x
    rw [h] at a
    have b := split_low y
    omega
  rw [k,b_step]
  simp [B,tail]
theorem b_lin {x y a b t : ℤ} (h : (x:F) = y) (e : (a:F) = b) :
    B (x-t*a) - B (y-t*b) = B x-B y-(t:F)*(B a-B b) := by
  have k : (↑(x-t*a) : F) = ↑(y-t*b) := by simp only [Int.cast_sub,Int.cast_mul,h,e]
  rw [← b_sub_eq k]
  have p := split_low a
  rw [e] at p
  have q := split_low b
  have u : a-b = 3*(tail a-tail b) := by omega
  rw [show x-t*a-(y-t*b) = x-y-t*(a-b) by ring,u,← mul_assoc t, mul_comm t 3,
    mul_assoc 3,b_sub,b_sub_eq h]
  simp [B]

theorem mod27 {x y : ℤ} (a : (x:F) = y) (b : B x = B y) (c : B (tail x) = B (tail y)) :
    x ≡ y [ZMOD 27] := by
  have h := split_mid x
  rw [a,b] at h
  have k := split_mid y
  have e : tail (tail x) ≡ tail (tail y) [ZMOD 3] := (ZMod.intCast_eq_intCast_iff _ _ 3).mp c
  rw [Int.modEq_iff_dvd] at e ⊢
  omega

theorem mod9_step {x y : ℤ} (a : (x:F) = y) (b : B x = B y) :
    3*x ≡ 3*y [ZMOD 27] := by
  have h := split_mid x
  rw [a,b] at h
  have k := split_mid y
  rw [Int.modEq_iff_dvd]
  omega

end Cube27
