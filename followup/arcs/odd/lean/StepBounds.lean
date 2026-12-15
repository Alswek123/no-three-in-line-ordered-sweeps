import LargePair

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse

/-- The degree parameter d is a distance to a conic. -/
def Wide (d q : ℕ) : Prop := 136*d^2+1 ≤ q+30*d

def width (d : ℕ) : ℕ := 2*d-1

def base (d q : ℕ) := (d+1)*(q+1-d)

def index (d b q : ℕ) := base d q - 2*b

def value (d b q : ℕ) := q+1-d + 2*b

variable {d q a b : ℕ}

theorem wide_le (hd : 2 ≤ d) (hq : Wide d q) : 200*d + 40 ≤ q := by
  unfold Wide at hq
  nlinarith

theorem shifts (hd : 2 ≤ d) (hq : Wide d q) (ha : 1 ≤ a) :
    RangeQ (width d) (q+a-width d) ∧ q+a-width d+1+width d=q+1+a := by
  have l := wide_le hd hq
  have e : width d + 1 = 2*d := by unfold width;omega
  refine ⟨?_,by omega⟩
  have t : q+a-width d+width d=q+a := by omega
  unfold Wide at hq
  unfold RangeQ
  nlinarith [congrArg (fun x : ℕ => x^2) e]

theorem base_id (hd : 2 ≤ d) (hq : Wide d q) :
    base d q+d*d = (d+1)*(q+1) - d := by
  have e := wide_le hd hq
  have s : q+1-d+d = q+1 := by omega
  rw [eq_comm,Nat.sub_eq_iff_eq_add (by nlinarith)]
  unfold base
  nlinarith

theorem window (hd : 2 ≤ d) (hq : Wide d q) (hb : b ≤ d) :
    d*(q+1) < index d b q ∧ index d b q + 2*b = base d q := by
  have e := wide_le hd hq
  have s : q+1-d+d=q+1 := by omega
  have l : d*(q+1)+2*b < base d q := by
    unfold Wide at hq
    unfold base
    nlinarith
  unfold index
  omega

theorem length_id (hd : 2 ≤ d) (hq : Wide d q) :
    value d b q + d = q+1+2*b := by
  have e := wide_le hd hq
  unfold value
  omega

theorem budget (hd : 2 ≤ d) (hq : Wide d q) (ha : 1 ≤ a) (had : a ≤ d)
    {n o : ℕ} (mn : q+3 ≤ n+d) (p : a = 1 ∨ n=q+1+a)
    (ho : o ≤ (d+1)*(q+1)) :
    o+(q+1+a-n)*(q+1)+(q+1+a)*(a-1) ≤ 2*d*(q+1) + d*d := by
  have e := wide_le hd hq
  rcases p with rfl|rfl
  · have f : q+1+1-n ≤ d-1 := by omega
    have g : d-1+1=d := by omega
    rw [Nat.sub_self,mul_zero,add_zero]
    nlinarith [Nat.mul_le_mul_right (q+1) f]
  · rw [Nat.sub_self,zero_mul,add_zero]
    have h : d-1+1=d := by omega
    have t := Nat.mul_le_mul (show q+1+a ≤ q+1+d by omega) (show a-1 ≤ d-1 by omega)
    nlinarith only [ho,t,congrArg (fun x : ℕ => (q+1+d)*x) h]

end Larger.Inverse

end OddSecants
