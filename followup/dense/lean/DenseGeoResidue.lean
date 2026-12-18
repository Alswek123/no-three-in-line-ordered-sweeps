import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Modular obstructions for the two-scale cap. -/
namespace Dense.Geo
set_option maxHeartbeats 1500000
variable {P q x y z t u : ℕ}

lemma cast_ne (hx : x < P) (hy : y < P) (h : x ≠ y) :
    (x : ZMod P) ≠ (y : ZMod P) := by
  intro eq
  have e := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at e
  exact h e

lemma sum_ne (h : 4*q < P)
    (hx : q+1 ≤ q*x%P ∧ q*x%P ≤ (P-1)/2)
    (hy : q+1 ≤ q*y%P ∧ q*y%P ≤ (P-1)/2) (ht : t ≤ q) (hu : u ≤ q) :
    (u:ZMod P) + t ≠ q * ((x:ZMod P) + y) := by
  intro eq
  have e : ((u+t:ℕ):ZMod P) = ((q*x%P+q*y%P:ℕ):ZMod P) := by
    rw [Nat.cast_add,Nat.cast_add,ZMod.natCast_mod,ZMod.natCast_mod,
      Nat.cast_mul,Nat.cast_mul,←mul_add]
    exact eq
  exact cast_ne (by omega) (by omega) (by omega) e

variable [Fact P.Prime]

lemma parabola (hx : x < P) (hy : y < P) (hz : z < P)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((y:ZMod P)-x)*((z:ZMod P)^2-(x:ZMod P)^2) -
    ((y:ZMod P)^2-(x:ZMod P)^2)*(z-(x:ZMod P)) ≠ 0 := by
  have a := sub_ne_zero.mpr (cast_ne hy hx hxy.symm)
  have b := sub_ne_zero.mpr (cast_ne hz hx hxz.symm)
  have c := sub_ne_zero.mpr (cast_ne hz hy hyz.symm)
  convert mul_ne_zero (mul_ne_zero a b) c using 1
  ring

lemma two_levels (h : 4*q < P) (xp : x < P) (yp : y < P)
    (hx : q+1 ≤ q*x%P ∧ q*x%P ≤ (P-1)/2)
    (hy : q+1 ≤ q*y%P ∧ q*y%P ≤ (P-1)/2) (ht : t ≤ q) (hu : u ≤ q)
    (hxy : x ≠ y) (htu : t ≠ u) :
    ((y:ZMod P)-x)*((u:ZMod P)^2-(t:ZMod P)^2) -
    ((y:ZMod P)^2-(x:ZMod P)^2)*(q*((u:ZMod P)-t)) ≠ 0 := by
  have a := sub_ne_zero.mpr (cast_ne yp xp hxy.symm)
  have b := sub_ne_zero.mpr (cast_ne (P:=P) (by omega : u < P) (by omega : t < P) htu.symm)
  have c := sub_ne_zero.mpr (sum_ne h hx hy ht hu)
  convert mul_ne_zero (mul_ne_zero a b) c using 1
  ring

end Dense.Geo
