import BandCross

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}
variable {d j k u v w n y h : ℕ}

theorem force_carrier {t : ℕ} (hh : 1 ≤ h) (hd : (2*h+1)^2+1 ≤ d)
    (hlim : 2*j+3*h^2+1 < 2*h*d)
    (cost : t ≤ d+2*j) (cover : u+v=d)
    (mx : d^2 ≤ d+u*t) (pairs : u*v+paired u ≤ t)
    (pencil : 2*(u*v)+v+paired u ≤ t+v^2) : v < h := by
  have big : 2*h+2 ≤ u := by
    by_contra! sm
    have g : t+3*h^2+1 < (2*h+1)*d := by nlinarith
    have a : (2*h+1)*(t+3*h^2+1) < (2*h+1)*((2*h+1)*d) :=
      Nat.mul_lt_mul_of_pos_left g (by omega)
    have b : (2*h+1)*((2*h+1)*d)+d ≤ d^2 := by
      nlinarith only [Nat.mul_le_mul_right d hd]
    nlinarith only [a,b,mx,Nat.mul_le_mul_right t (show u ≤ 2*h+1 by omega),
      Nat.zero_le ((2*h+1)*(3*h^2+1))]
  have f : u ≤ paired u+1 := by unfold paired; omega
  have few : v ≤ 2*h := by
    by_contra! mc
    have i := Nat.mul_le_mul (show 2*h+1 ≤ v by omega) big
    have z : v*(2*h+2)+(2*h+1)*u ≤ v*u+(2*h+1)*(2*h+2) := by
      nlinarith [Nat.sub_add_cancel (show 2*h+1 ≤ v by omega),
        Nat.sub_add_cancel big, Nat.zero_le ((v-(2*h+1))*(u-(2*h+2))),
        Nat.mul_le_mul_right (v-(2*h+1)) big,
        congrArg (fun z => z*u) (Nat.sub_add_cancel (show 2*h+1 ≤ v by omega)),
        congrArg (fun z => z*(2*h+2)) (Nat.sub_add_cancel (show 2*h+1 ≤ v by omega))]
    have a : h^2+6*h+3 ≤ d := by nlinarith
    nlinarith only [z,a,cover,hlim,cost,pairs,f,congrArg (fun x => 2*h*x) cover]
  by_contra! hv
  have c : 3*(v+h) ≤ 2*d := by nlinarith
  have z : 3*v^2+2*h*d ≤ 3*h^2+2*v*d := by
    have r := Nat.sub_add_cancel hv
    nlinarith only [Nat.mul_le_mul_left (v-h) c,congrArg (fun x => x*(v+h)) r,
      congrArg (fun x => x*d) r]
  nlinarith only [z,congrArg (fun x => x*v) cover,cover,hlim,cost,pencil,f]

end Larger.Inverse

end OddSecants
