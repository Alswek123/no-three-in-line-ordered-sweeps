import CubeShape
import Mathlib.Tactic.Ring.RingNF

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

theorem f6  : (6 :F)=0 := by decide
theorem f9  : (9 :F)=0 := by decide
theorem f12 : (12:F)=0 := by decide
theorem f15 : (15:F)=0 := by decide
theorem f18 : (18:F)=0 := by decide
theorem f21 : (21:F)=0 := by decide
theorem f24 : (24:F)=0 := by decide
theorem f27 : (27:F)=0 := by decide

macro "fring" : tactic =>
  `(tactic| (apply sub_eq_zero.mp
             ring_nf
             all_goals simp only [three,f6,f9,f12,f15,f18,f21,f24,f27,neg_zero,
               zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub]))

variable {A : Type} [AddCommMonoid A]

theorem perm_sum (f : F → A) (g : F → F) (h : Function.Injective g) :
    ∑ x, f (g x) = ∑ x, f x :=
  Fintype.sum_bijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h,rfl⟩) _ _ (fun _ => rfl)
theorem plusSum (f : F → A) (c : F) : ∑ x, f (c+x) = ∑ x, f x :=
  perm_sum f _ (fun _ _ h => add_left_cancel h)
theorem minusSum (f : F → A) (c : F) : ∑ x, f (c-x) = ∑ x, f x :=
  perm_sum f _ (fun _ _ h => sub_right_inj.mp h)
theorem movePlus (f : F → A) (c : F) : ∑ x, f (x+c) = ∑ x, f x :=
  perm_sum f _ (fun _ _ h => add_right_cancel h)
theorem moveMinus (f : F → A) (c : F) : ∑ x, f (x-c) = ∑ x, f x :=
  perm_sum f _ (fun _ _ h => sub_left_inj.mp h)
theorem byD (f : F → F → A) :
    ∑ c, ∑ s, f c s = ∑ d, ∑ s, f (d-s) s := by
  rw [sum_comm,sum_comm (f:=fun d s => f (d-s) s)]
  exact sum_congr rfl (fun s _ => (moveMinus (fun d => f d s) s).symm)
theorem byE (f : F → F → A) :
    ∑ c, ∑ s, f c s = ∑ e, ∑ s, f (e+s) s := by
  rw [sum_comm,sum_comm (f:=fun e s => f (e+s) s)]
  exact sum_congr rfl (fun s _ => (movePlus (fun e => f e s) s).symm)
theorem byD' (f : F → F → A) :
    ∑ c, ∑ s, f (c+s) s = ∑ d, ∑ s, f d s := by
  rw [byD (fun c s => f (c+s) s)]
  simp
theorem byE' (f : F → F → A) :
    ∑ c, ∑ s, f (c-s) s = ∑ e, ∑ s, f e s := by
  rw [byE (fun c s => f (c-s) s)]
  simp

theorem addMoment (f : F → F) (c : F) :
    ∑ s, s*f (c+s) = (∑ s, s*f s) - c*∑ s, f s := by
  have g := plusSum (fun s => (s-c)*f s) c
  simpa only [add_sub_cancel_left,sub_mul,sum_sub_distrib,← mul_sum] using g
theorem subMoment (f : F → F) (c : F) :
    ∑ s, s*f (c-s) = c*(∑ s, f s) - ∑ s, s*f s := by
  have g := minusSum (fun s => (c-s)*f s) c
  simpa only [sub_sub_cancel,sub_mul,sum_sub_distrib,← mul_sum] using g
@[simp] theorem sumField (a : F) : (∑ _ : F, a) = 0 := by rw [fsum];fring
@[simp] theorem sumF : ∑ x : F, x = 0 := by rw [fsum];ring
@[simp] theorem sumF2 : ∑ x : F, x^2 = -1 := by rw [fsum];fring
theorem coef (a b c : F) (e : ∀ t : F, a + b*t + c*t^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have i := e 0
  have j := e 1
  have k := e (-1)
  exact ⟨by simpa using i,by linear_combination (norm := fring) k-j,
    by linear_combination (norm := fring) 2*i-j-k⟩

/-- Balanced representatives in the auxiliary ring of second and third digits. -/
abbrev D := ZMod 9
def I (t : F) : D := R t
def E : F →+ D where
  toFun x := 3*I x
  map_zero' := by decide
  map_add' := by decide
theorem E_inj : Function.Injective E := by
  have f : ∀ x y : F, E x = E y → x = y := by decide
  exact fun _ _ => f _ _
@[simp] theorem i0 : I 0 = 0 := by decide
@[simp] theorem i1 : I 1 = 1 := by decide
@[simp] theorem i_neg : ∀ x, I (-x) = -I x := by decide
@[simp] theorem i_mul : ∀ x y, I (x*y) = I x*I y := by decide
theorem i_sum : ∑ x, I x = 0 := by rw [fsum];simp
theorem e_one : E 1 = 3 := by decide
theorem e_mul : ∀ x y, I x * E y = E (x*y) := by decide
theorem mul_e : ∀ x y, E x * I y = E (x*y) := by decide
theorem e_e : ∀ x y, E x * E y = 0 := by decide
theorem e_cast (x : ℤ) : E x = 3 * (x : D) := by
  change 3*(R (x:F):D) = _
  have h : (R (x:F) : D) + 3*(tail x:D) = (x:D) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat] using congrArg (fun v : ℤ => (v:D)) (split_low x)
  have nine : (9:D) = 0 := by decide
  linear_combination -3*h + 6*h - (tail x:D)*nine
theorem e_split (x : ℤ) : (x:D) = I x + E (B x) := by
  unfold B
  rw [e_cast]
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,I] using
    (congrArg (fun v : ℤ => (v:D)) (split_low x)).symm
theorem e_alt (x : ℤ) : (x:D) = I x + 3*(tail x:D) := by rw [e_split];unfold B;rw [e_cast]

theorem e_add (x y : F) : E (x+y) = E x + E y := map_add _ _ _
theorem e_sub (x y : F) : E (x-y) = E x - E y := map_sub _ _ _
theorem e_neg (x : F) : E (-x) = -(E x) := map_neg _ _
theorem e_sum (f : F → F) : (∑ x, E (f x)) = E (∑ x, f x) := by rw [map_sum]
theorem e3 (x : F) : 3*I x=E x := rfl

def K (c s : F) : F := B (R (c+s)-R s)
def Jm (c s : F) : F := B (R (c-s)+R s)
theorem kc : ∀ s, ∑ c, K c s = -s := by intro s;rw [fsum];revert s;decide
theorem jc : ∀ s, ∑ c, Jm c s = s := by intro s;rw [fsum];revert s;decide
theorem ks : ∀ c, ∑ s, K c s = -c := by intro c;rw [fsum];revert c;decide
theorem js : ∀ c, ∑ s, Jm c s = -c := by intro c;rw [fsum];revert c;decide
theorem kd : ∀ d, ∑ s, K (d-s) s = d := by intro d;rw [fsum];revert d;decide
theorem jd : ∀ d, ∑ s, Jm (d-s) s = 0 := by intro d;rw [fsum];revert d;decide
theorem ke : ∀ e, ∑ s, K (e+s) s = 0 := by intro e;rw [fsum];revert e;decide
theorem je : ∀ e, ∑ s, Jm (e+s) s = e := by intro e;rw [fsum];revert e;decide

end Cube27
