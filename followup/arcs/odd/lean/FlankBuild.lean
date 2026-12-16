import FlankPick
import BandParams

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
variable {d j k u v w n y h a b c e : ℕ}

/-- The finite geometric test at the switch between two possible values. -/
def AxisTest (F : Type*) [Field F] [Fintype F] (d k j : ℕ) : Prop :=
  ∃ l : PG F, ∃ A : Finset (PG F), multiplicity (conic F) l=2 ∧
    A ⊆ conic F ∧ multiplicity A l=0 ∧ A.card=k ∧
    2*d*k+4+4*(exterior F ∩ shadow A l).card ≤ 2*j+3*k^2+k%2+2*k

theorem FrameData.test (r : FrameData A B l d k) (h : Odd (Fintype.card F)) (even : Even d)
    (w : (oddSecants (conic F ∆ (A ∪ B))).card+2*j=Fintype.card F+1+d*Fintype.card F) :
    AxisTest F d k j := by
  refine ⟨l,A,r.sec,r.sel,r.off,r.ac,?_⟩
  rw [(r.weight h even).mp w]
  have z := shadow_charge r.off r.sub
  omega

theorem extra_count {s : ℕ} (even : Even d) (peq : j%2=k%2)
    (hi : 2*j+3*(k+1)^2+1 < 2*(k+1)*d)
    (ok : 2*d*k+4+4*s ≤ 2*j+3*k^2+k%2+2*k) :
    ∃ e, 2*e+2*k+4 ≤ d ∧ 2*j+3*k^2+k%2+2*k=2*d*k+4+4*(s+e) := by
  have p := square_four k
  have r : (2*d*k)%4=0 := by
    obtain ⟨x,rfl⟩ := even
    rw [show 2*(x+x)*k=4*(x*k) by ring]
    omega
  have eq : (2*j+3*k^2+k%2+2*k)%4=0 := by omega
  let e := (2*j+3*k^2+k%2+2*k-(2*d*k+4+4*s))/4
  have a : 2*j+3*k^2+k%2+2*k=2*d*k+4+4*(s+e) := by unfold e;omega
  exact ⟨e,by nlinarith [show k%2 ≤ 1 by omega],a⟩

theorem test_frame (hd : (2*k+3)^2 < d) (even : Even d)
    (h : Odd (Fintype.card F)) (hq : 2*d+1 ≤ Fintype.card F)
    (peq : j%2=k%2) (hi : 2*j+3*(k+1)^2+1 < 2*(k+1)*d)
    (ok : AxisTest F d k j) :
    ∃ S : Finset (PG F), S.card+2*(k+2)=Fintype.card F+1+d ∧
      (oddSecants S).card+2*j=Fintype.card F+1+d*Fintype.card F := by
  obtain ⟨l,A,sec,sa,off,ac,ineq⟩ := ok
  obtain ⟨e,ec,eq⟩ := extra_count even peq hi ineq
  let P := (conic F ∩ linePoints l) ∪ shadow A l
  have ps : P ⊆ linePoints l := union_subset inter_subset_right (shadow_sub off)
  have n : (conic F ∩ linePoints l).card=2 := by rwa [← as_inter]
  have f : P.card+e ≤ d-k := by
    have y : P.card ≤ (conic F ∩ linePoints l).card+(shadow A l).card := card_union_le ..
    have z : (shadow A l).card ≤ (rays A).card := card_image_le
    have t := ray_size (odd_char h) sa
    rw [ac] at t
    have u : k^2+k ≤ d := by nlinarith
    omega
  have q : exterior F ∩ P=exterior F ∩ shadow A l := by
    have z : Disjoint (exterior F) (conic F ∩ linePoints l) := disjoint_left.mpr
      fun _ hp hx => (ext_pencil (odd_char h) hp).1 (mem_inter.mp hx).1
    unfold P
    rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp z,empty_union]
  obtain ⟨B,sb,sp,bc,eB,w⟩ := add_on_secant h sec ps (subset_union_left ..) f (by omega)
  have r : FrameData A B l d k := ⟨sec,sa,off,ac,sb,w,by omega⟩
  have ms := shadow_paid off (show shadow A l ⊆ B from (subset_union_right ..).trans sp)
  refine ⟨_,r.value,(r.weight h even).mpr ?_⟩
  rw [eB,q,ms,add_zero,eq]

end Larger.Inverse

end OddSecants
