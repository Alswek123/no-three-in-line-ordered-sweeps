import AreaFrame

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

open Oval
variable [Field F]
def crossRow (P Q : F × F) : Vec F →ₗ[F] F where
  toFun v := (Q.1-P.1)*(v.2.1-P.2*v.2.2) - (Q.2-P.2)*(v.1-P.1*v.2.2)
  map_add' u v := by simp;ring
  map_smul' k u := by simp;ring

lemma cross_lift (P Q R : F × F) : crossRow P Q (liftPt R) = det P Q R := by
  simp [crossRow,liftPt,det]

namespace Frame
variable (M : Frame F) (P Q R : F × F)

def scaleBy (U : F × F) := M.w M.d/M.w U*det M.a M.b M.c

lemma scale_ne (h : M.near P) : M.scaleBy P ≠ 0 :=
  mul_ne_zero (div_ne_zero M.origin_ok.2.2 h.2.2) M.abc

lemma mx_inj : Function.Injective M.Mx := by
  suffices H : ∀ z, M.Mx z = 0 → z = 0 by
    intro x y h
    exact sub_eq_zero.mp (H _ (by rw [map_sub,h,sub_self]))
  rintro ⟨x,y,z⟩ eq
  have ha := congrArg (crossRow M.b M.c) eq
  have hb := congrArg (crossRow M.c M.a) eq
  have hc := congrArg (crossRow M.a M.b) eq
  have ev (x y z : F) : M.Mx (x,y,z) =
      x • (M.u M.d • liftPt M.a) + y • (M.v M.d • liftPt M.b) +
      z • (M.w M.d • liftPt M.c) := rfl
  have rot (a b c : F × F) : det b c a = det a b c := by unfold det; ring
  have rep (a b : F × F) : det a b a = 0 := by simp [det]
  have last (a b : F × F) : det a b b = 0 := by unfold det;ring
  have a1 : det M.b M.c M.a ≠ 0 := by rw [rot M.a M.b M.c];exact M.abc
  have b1 : det M.c M.a M.b ≠ 0 := by rw [rot M.b M.c M.a];exact a1
  have n := M.origin_ok
  simp only [ev,map_zero,map_add,map_smul,smul_eq_mul,cross_lift,rep,last,
    mul_zero,add_zero,zero_add] at ha hb hc
  have hx := (mul_eq_zero.mp ha).resolve_right (mul_ne_zero n.1 a1)
  have hy := (mul_eq_zero.mp hb).resolve_right (mul_ne_zero n.2.1 b1)
  have hz := (mul_eq_zero.mp hc).resolve_right (mul_ne_zero n.2.2 M.abc)
  exact Prod.ext hx (Prod.ext hy hz)

lemma view_inj (h : M.near P) (k : M.near Q) (e : M.view P = M.view Q) : P=Q := by
  have he := congrArg (fun u => M.Mx (liftPt u)) e
  change M.Mx (liftPt (M.view P)) = M.Mx (liftPt (M.view Q)) at he
  rw [M.scaled P h,M.scaled Q k] at he
  change M.scaleBy P • liftPt P = M.scaleBy Q • liftPt Q at he
  simp only [liftPt,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one] at he
  obtain ⟨u,v,w⟩ := he
  rw [← w] at u v
  exact Prod.ext (mul_left_cancel₀ (M.scale_ne P h) u) (mul_left_cancel₀ (M.scale_ne P h) v)

lemma preserves (h : M.near P) (k : M.near Q) (r : M.near R) (x : M.X P ≠ M.X Q)
    (ne : det P Q R ≠ 0) : det (M.view P) (M.view Q) (M.view R) ≠ 0 := by
  intro bad
  have a : (M.X Q-M.X P) • liftPt (M.view R) =
      (M.X Q-M.X R) • liftPt (M.view P)+(M.X R-M.X P) • liftPt (M.view Q) := by
    simp only [liftPt,Prod.ext_iff,view,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Prod.fst_add,Prod.snd_add]
    simp only [det,view] at bad
    refine ⟨by ring,?_,by ring⟩
    linear_combination bad
  have d := congrArg (fun z => crossRow P Q (M.Mx z)) a
  dsimp only at d
  have d1 : det P Q P = 0 := by simp [det]
  have d2 : det P Q Q = 0 := by unfold det;ring
  simp only [map_smul,map_add,M.scaled P h,M.scaled Q k,M.scaled R r,
    cross_lift,d1,d2,smul_eq_mul,mul_zero,add_zero] at d
  exact mul_ne_zero (sub_ne_zero.mpr x.symm) (mul_ne_zero (M.scale_ne R r) ne) d

end Frame

end LatticeAreas
