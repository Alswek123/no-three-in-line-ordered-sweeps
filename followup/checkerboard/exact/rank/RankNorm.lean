import Field
import Mathlib.Data.ZMod.Basic

/-! Faithful real evaluation on the integral order.
The norm calculation uses only the cubic and a descent modulo five. -/
namespace Board.Rank
noncomputable section

def form {R : Type} [CommRing R] (x y z : R) : R :=
  let b := x-24*z
  let c := 306*z-24*y
  let d := y-12*z
  let e := x-12*y+120*z
  x*(b*e-c*d) + 18*z*(c*z-y*e) + (18*y-216*z)*(y*d-b*z)

def cofactor (a : Z) : Z :=
  let b := a.x-24*a.z
  let c := 306*a.z-24*a.y
  let d := a.y-12*a.z
  let e := a.x-12*a.y+120*a.z
  ⟨b*e-c*d,c*a.z-a.y*e,a.y*d-b*a.z⟩

theorem norm_eq (a : Z) :
    a.mul (cofactor a) = Z.of (form a.x a.y a.z) := by
  simp only [cofactor,Z.mul,Z.of,form,Z.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem five : ∀ x y z : ZMod 5, form x y z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  decide +kernel

variable (r : Root)

theorem divisible (x y z : ℤ) (h : ev r ⟨x,y,z⟩ = 0) :
    (5:ℤ) ∣ x ∧ (5:ℤ) ∣ y ∧ (5:ℤ) ∣ z := by
  have q := congrArg (ev r) (norm_eq ⟨x,y,z⟩)
  rw [ev_mul,h,zero_mul,ev_of] at q
  have n : form x y z = 0 := by exact_mod_cast q.symm
  have w : form (x:ZMod 5) y z = 0 := by
    have u := congrArg (fun k : ℤ => (k : ZMod 5)) n
    simpa only [form,Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_sub,Int.cast_zero] using u
  obtain ⟨a,b,c⟩ := five _ _ _ w
  exact ⟨(CharP.intCast_eq_zero_iff (ZMod 5) 5 x).mp a,
         (CharP.intCast_eq_zero_iff (ZMod 5) 5 y).mp b,
         (CharP.intCast_eq_zero_iff (ZMod 5) 5 z).mp c⟩

theorem faithful (x y z : ℤ) (h : ev r ⟨x,y,z⟩ = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := divisible r x y z h
  by_cases k : a = 0 ∧ b = 0 ∧ c = 0
  · simp [k.1,k.2.1,k.2.2]
  have e : ev r ⟨a,b,c⟩ = 0 := by
    have t : ev r ⟨5*a,5*b,5*c⟩ = 5 * ev r ⟨a,b,c⟩ := by
      simp only [ev,Int.cast_mul,Int.cast_ofNat]
      ring
    rw [t] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  exact False.elim (k (faithful a b c e))
termination_by x.natAbs + y.natAbs + z.natAbs
decreasing_by
  omega

end
end Board.Rank
