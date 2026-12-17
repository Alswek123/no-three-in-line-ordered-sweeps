import AreaProject

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

open Oval
variable [Field F]

def standardPt (t x : F) : F × F := (x,(1-t)*x/(x-t))
def legal (P : F × F) := P.1 ≠ 0 ∧ P.2 ≠ 0 ∧ P.1 ≠ 1 ∧ P.2 ≠ 1 ∧ P.1 ≠ P.2
def onCurve (t : F) (P : F × F) : Prop :=
  P.1*P.2 = t*P.2+(1-t)*P.1

lemma param_ne {t : F} {P : F × F} (h : legal P) (e : onCurve t P) : t ≠ 0 ∧ t ≠ 1 := by
  unfold onCurve at e
  constructor
  · intro bad
    apply mul_ne_zero h.1 (sub_ne_zero.mpr h.2.2.2.1)
    rw [bad] at e
    linear_combination e
  intro bad
  apply mul_ne_zero (sub_ne_zero.mpr h.2.2.1) h.2.1
  rw [bad] at e
  linear_combination e

lemma param_unique {t s : F} {P : F × F} (h : legal P) (e : onCurve t P)
    (f : onCurve s P) : t = s := by
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (sub_ne_zero.mpr h.2.2.2.2)
  unfold onCurve at e f
  linear_combination e-f

lemma curve_point {t : F} {P : F × F} (h : t ≠ 1) (hx : P.1 ≠ 0)
    (e : onCurve t P) : P.1 ≠ t ∧ P = standardPt t P.1 := by
  have u : P.2*(P.1-t) = (1-t)*P.1 := by unfold onCurve at e;linear_combination e
  have v : P.1-t ≠ 0 := fun z => mul_ne_zero (sub_ne_zero.mpr h.symm) hx
    (by rw [← u,z,mul_zero])
  exact ⟨sub_ne_zero.mp v,Prod.ext rfl ((eq_div_iff v).mpr u)⟩

lemma scale_parab {P : Vec F} (h : parabEq P) (c : F) : parabEq (c • P) := by
  simp only [parabEq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [mul_pow,h]
  ring

variable [Fintype F]

theorem Frame.curve (M : Frame F) (T : Vec F →ₗ[F] Vec F) (inj : Function.Injective T)
    (a : parabEq (T (liftPt M.a))) (b : parabEq (T (liftPt M.b)))
    (c : parabEq (T (liftPt M.c))) (d : parabEq (T (liftPt M.d)))
    {R : F × F} (hr : M.near R) (good : legal (M.view R))
    (cover : parabEq (T (liftPt R))) :
    ∃ t : F, t ≠ 0 ∧ t ≠ 1 ∧ ∀ P : F × F, M.near P →
      parabEq (T (liftPt P)) → onCurve t (M.view P) := by
  let L := T.comp M.Mx
  have l (p : Vec F) : L p = T (M.Mx p) := rfl
  obtain ⟨aa,bb,cc,dd,ee,gg,hq⟩ := expands L
  have e1 : M.Mx (1,0,0) = M.u M.d • liftPt M.a := by simp [Mx,mix]
  have e2 : M.Mx (0,1,0) = M.v M.d • liftPt M.b := by simp [Mx,mix]
  have e3 : M.Mx (0,0,1) = M.w M.d • liftPt M.c := by simp [Mx,mix]
  have cx := (hq 1 0 0).mp (by rw [l,e1,map_smul]; exact scale_parab a _)
  have cy := (hq 0 1 0).mp (by rw [l,e2,map_smul]; exact scale_parab b _)
  have cz := (hq 0 0 1).mp (by rw [l,e3,map_smul]; exact scale_parab c _)
  simp [quad] at cx cy cz
  subst aa cc gg
  have step (P : F × F) (hp : M.near P) (hu : parabEq (T (liftPt P))) :
      bb*(M.view P).1*(M.view P).2+dd*(M.view P).2+ee*(M.view P).1=0 := by
    have hx : parabEq (L (liftPt (M.view P))) := by
      rw [l,M.scaled P hp,map_smul]
      exact scale_parab hu _
    simpa [quad] using (hq (M.view P).1 (M.view P).2 1).mp hx
  have one := step _ M.origin_ok d
  rw [M.origin] at one
  simp only [mul_one] at one
  have bn : bb ≠ 0 := by
    intro be
    have r := step _ hr cover
    rw [be] at r one
    have dn : dd = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr good.2.2.2.2)
      linear_combination (M.view R).1 * one - r
    have en : ee = 0 := by simpa [dn] using one
    have li : Function.Injective L := inj.comp M.mx_inj
    obtain ⟨⟨x,y,z⟩,he⟩ := Finite.surjective_of_injective li (1,0,0)
    have no := (hq x y z).mpr (by simp [quad,be,dn,en])
    simp [parabEq,he] at no
  let t := -dd/bb
  have td : t*bb = -dd := div_mul_cancel₀ _ bn
  have all (P : F × F) (h : M.near P) (u : parabEq (T (liftPt P))) : onCurve t (M.view P) := by
    unfold onCurve
    apply mul_left_cancel₀ bn
    linear_combination step P h u - (M.view P).1*one +
      ((M.view P).1 - (M.view P).2)*td
  exact ⟨t,(param_ne good (all _ hr cover)).1,(param_ne good (all _ hr cover)).2,all⟩

end LatticeAreas
