import FlankBuild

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

theorem frame_data (ht : (2:F) ≠ 0) (sz : R.card=d)
    (c : (conic F ∩ R).card=k+2) (t : (R \ linePoints l).card ≤ k) :
    FrameData (R \ linePoints l) (R ∩ linePoints l) l d k := by
  let A := R \ linePoints l
  let B := R ∩ linePoints l
  have dis : Disjoint A B :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2
  have eq : A ∪ B=R := by ext;simp [A,B];tauto
  have i : (conic F ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have u : (conic F ∩ B).card ≤ multiplicity (conic F) l := by
    rw [as_inter]
    exact card_le_card (inter_subset_inter (Subset.refl _) inter_subset_right)
  have w := arc_conic ht l
  change A.card ≤ k at t
  rw [← eq,inter_union_distrib_left] at c
  have y := card_union_le (conic F ∩ A) (conic F ∩ B)
  have v := card_union_of_disjoint dis
  rw [eq,sz] at v
  have g : conic F ∩ A=A := eq_of_subset_of_card_le inter_subset_right (by omega)
  refine ⟨by omega,inter_eq_right.mp g,?_,by change A.card=k;omega,inter_subset_right,
    by change (conic F ∩ B).card=2;omega,by change k+B.card=d;omega⟩
  rw [as_inter,card_eq_zero]
  ext
  simp

theorem band_necessary (hd : (2*k+3)^2 < d) (even : Even d)
    (hi : 2*j+3*(k+1)^2+1 < 2*(k+1)*d)
    (h : Odd (Fintype.card F)) (hq : Wide (d+2) (Fintype.card F))
    (S : Finset (PG F)) (he : Even S.card)
    (size : S.card+2*j=Fintype.card F+1+d*Fintype.card F)
    (out : (oddSecants S).card+2*(k+2)=Fintype.card F+1+d) :
    AxisTest F d k j := by
  have b : 2*j ≤ Fintype.card F := by
    unfold Wide at hq
    nlinarith [Nat.mul_le_mul_right d (show k+1 ≤ d by nlinarith)]
  obtain ⟨R,sz,m,z⟩ := decode (d:=d) (D:=d+2) (by nlinarith) (le_refl _) hq h even
    S he (by omega) (by omega) (by rw [add_mul,one_mul,mul_add,mul_one];omega)
  have c := delta_size (conic F) R
  rw [conic_size,sz,m] at c
  have e : (oddSecants (conic F ∆ R)).card+2*j=Fintype.card F+1+R.card*Fintype.card F := by
    rw [z,sz,size]
  have u := paired_defect (odd_char h) R e
  obtain ⟨l,t⟩ := dense_line R (Nat.succ_pos k) (by rw [sz,show 2*(k+1)+1=2*k+3 by omega];exact hd)
    (j:=j) (by rw [sz];exact hi) (by omega)
  have r := frame_data (odd_char h) sz (k:=k) (by omega) (l:=l) (by omega)
  apply r.test h even
  have v : (R \ linePoints l) ∪ (R ∩ linePoints l)=R := by ext;simp;tauto
  rw [v,z,size]

end Larger.Inverse

end OddSecants
