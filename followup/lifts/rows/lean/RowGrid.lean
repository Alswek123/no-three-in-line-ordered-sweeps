import RowDef
import Mathlib.Tactic.LinearCombination

namespace RowPacking

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

/- The primitive direction has integral Bezout coefficients u,v.
All multiples live on a single residue progression in the line parameter. -/

theorem grid_divisor {x y a b t d : ℤ} (hx : d ∣ x + t*a) (hy : d ∣ y + t*b) :
    d ∣ x*b-y*a := by
  convert dvd_sub (dvd_mul_of_dvd_left hx b) (dvd_mul_of_dvd_left hy a) using 1
  ring

theorem same_residue {x y a b u v t s d : ℤ} (h : u*a+v*b=1)
    (hx : d ∣ x + t*a) (hy : d ∣ y + t*b)
    (kx : d ∣ x + s*a) (ky : d ∣ y + s*b) : d ∣ t-s := by
  have he : t-s = u*((x+t*a)-(x+s*a))+v*((y+t*b)-(y+s*b)) := by
    linear_combination -(t-s) * h
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_sub hx kx) u) (dvd_mul_of_dvd_right (dvd_sub hy ky) v)

theorem rank_two {x y a b u v : ℤ} (h : u*a+v*b=1) (hv : a*y=b*x) :
    x = a*(u*x+v*y) ∧ y = b*(u*x+v*y) := by
  constructor
  · linear_combination -x*h - v*hv
  · linear_combination -y*h + u*hv

theorem shear {x y z u v w : ℤ} :
    (z-x)*(v-y)=(u-x)*(w-y) ↔
    (z-x)*((u+v)-(x+y))=(u-x)*((z+w)-(x+y)) := by
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

theorem scale_two {x y z u v w : ℤ} :
    (2*z-2*x)*(2*v-2*y)=(2*u-2*x)*(2*w-2*y) ↔
    (z-x)*(v-y)=(u-x)*(w-y) := by
  constructor
  · intro h
    have he : 4*((z-x)*(v-y)-(u-x)*(w-y))=0 := by linear_combination h
    omega
  · intro h
    linear_combination 4*h

end RowPacking
