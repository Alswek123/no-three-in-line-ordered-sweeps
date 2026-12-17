import AreaBase
import CyclicConic

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

open Oval
variable [Field F]

structure Frame (F : Type) [Field F] where
  a : F × F
  b : F × F
  c : F × F
  d : F × F
  abc : det a b c ≠ 0
  dbc : det d b c ≠ 0
  adc : det a d c ≠ 0
  abd : det a b d ≠ 0

namespace Frame
variable (M : Frame F) (P Q R : F × F)

def u := det P M.b M.c
def v := det M.a P M.c
def w := det M.a M.b P
def near := M.u P ≠ 0 ∧ M.v P ≠ 0 ∧ M.w P ≠ 0
def X := M.u P*M.w M.d/(M.w P*M.u M.d)
def Y := M.v P*M.w M.d/(M.w P*M.v M.d)
def view : F × F := (M.X P,M.Y P)

lemma origin_ok : M.near M.d := ⟨M.dbc,M.adc,M.abd⟩

lemma origin : M.view M.d = (1,1) := by
  have hu := M.origin_ok
  unfold near at hu
  unfold view X Y
  rw [mul_comm (M.w M.d) (M.u M.d),mul_comm (M.w M.d) (M.v M.d),
    div_self (mul_ne_zero hu.1 hu.2.2),div_self (mul_ne_zero hu.2.1 hu.2.2)]

lemma nonzero (h : M.near P) : M.X P ≠ 0 ∧ M.Y P ≠ 0 :=
  ⟨div_ne_zero (mul_ne_zero h.1 M.origin_ok.2.2) (mul_ne_zero h.2.2 M.origin_ok.1),
   div_ne_zero (mul_ne_zero h.2.1 M.origin_ok.2.2) (mul_ne_zero h.2.2 M.origin_ok.2.1)⟩

lemma chordX (h : M.near P) (k : M.near Q) (d : det P M.b Q ≠ 0) : M.X P ≠ M.X Q := by
  intro e
  have hn := M.origin_ok
  have t := (div_eq_div_iff (mul_ne_zero h.2.2 hn.1) (mul_ne_zero k.2.2 hn.1)).mp e
  have a : M.u P*M.w Q-M.u Q*M.w P = det M.a M.b M.c*det P M.b Q := by
    unfold u w det
    ring
  apply mul_ne_zero M.abc d
  rw [← a]
  apply mul_left_cancel₀ (mul_ne_zero hn.1 hn.2.2)
  linear_combination t

lemma chordY (h : M.near P) (k : M.near Q) (d : det M.a P Q ≠ 0) : M.Y P ≠ M.Y Q := by
  intro e
  have hn := M.origin_ok
  have t := (div_eq_div_iff (mul_ne_zero h.2.2 hn.2.1) (mul_ne_zero k.2.2 hn.2.1)).mp e
  have a : M.v P*M.w Q-M.v Q*M.w P = det M.a M.b M.c*det M.a P Q := by
    unfold v w det
    ring
  apply mul_ne_zero M.abc d
  rw [← a]
  apply mul_left_cancel₀ (mul_ne_zero hn.2.1 hn.2.2)
  linear_combination t

lemma unequal (h : M.near P) (d : det P M.d M.c ≠ 0) : M.X P ≠ M.Y P := by
  intro e
  have hn := M.origin_ok
  have t := (div_eq_div_iff (mul_ne_zero h.2.2 hn.1) (mul_ne_zero h.2.2 hn.2.1)).mp e
  have a : M.u P*M.v M.d-M.u M.d*M.v P = det M.a M.b M.c*det P M.d M.c := by
    unfold u v det
    ring
  apply mul_ne_zero M.abc d
  rw [← a]
  apply mul_left_cancel₀ (mul_ne_zero h.2.2 hn.2.2)
  linear_combination t

def Mx := mix (M.u M.d • liftPt M.a) (M.v M.d • liftPt M.b) (M.w M.d • liftPt M.c)

lemma coordinates :
    M.u P • liftPt M.a + M.v P • liftPt M.b + M.w P • liftPt M.c =
      det M.a M.b M.c • liftPt P := by
  simp only [Prod.ext_iff,liftPt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,u,v,w,det]
  constructor
  · ring
  constructor <;> ring

lemma scaled (h : M.near P) :
    M.Mx (liftPt (M.view P)) = (M.w M.d/M.w P*det M.a M.b M.c) • liftPt P := by
  have hn := M.origin_ok
  have ex : M.X P*M.u M.d = M.w M.d/M.w P*M.u P := by
    unfold X
    field_simp [h.2.2,hn.1]
    ring
  have ey : M.Y P*M.v M.d = M.w M.d/M.w P*M.v P := by
    unfold Y
    field_simp [h.2.2,hn.2.1]
    ring
  have ez : M.w M.d/M.w P*M.w P = M.w M.d := div_mul_cancel₀ _ h.2.2
  rw [mul_smul,← M.coordinates P,smul_add,smul_add,smul_smul,smul_smul,smul_smul]
  change M.X P • (M.u M.d • liftPt M.a) + M.Y P • (M.v M.d • liftPt M.b) +
    (1:F) • (M.w M.d • liftPt M.c) = _
  rw [smul_smul,smul_smul,one_smul,ex,ey,ez]

end Frame

end LatticeAreas
