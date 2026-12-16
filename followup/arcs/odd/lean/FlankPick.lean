import FlankTotal
import FlankProject
import FlankRays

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

theorem add_on_secant {P : Finset (PG F)} (h : Odd (Fintype.card F))
    (sec : multiplicity (conic F) l=2) (ps : P ⊆ linePoints l)
    (pe : conic F ∩ linePoints l ⊆ P) (hu : P.card+e ≤ u)
    (big : 2*u+1 ≤ Fintype.card F) :
    ∃ B : Finset (PG F), B ⊆ linePoints l ∧ P ⊆ B ∧ B.card=u ∧
      (exterior F ∩ B).card=(exterior F ∩ P).card+e ∧ (conic F ∩ B).card=2 := by
  have ci := inside_count h sec
  have ce := sec_ext h sec
  have f : e ≤ ((exterior F ∩ linePoints l) \ P).card := by
    have z : (exterior F ∩ linePoints l).card ≤
        ((exterior F ∩ linePoints l) \ P).card+P.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨E,sE,cE⟩ := exists_subset_card_eq f
  have s : E ⊆ exterior F ∩ linePoints l := sE.trans sdiff_subset
  have d : Disjoint P E := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sE hy)).2 hx
  have g : (P ∪ E).card=P.card+e := by rw [card_union_of_disjoint d,cE]
  have a : u-(P.card+e) ≤ (inside l \ (P ∪ E)).card := by
    have z : (inside l).card ≤
        (inside l \ (P ∪ E)).card+(P ∪ E).card := card_le_card_sdiff_add_card
    omega
  obtain ⟨I,sI,cI⟩ := exists_subset_card_eq a
  have si : I ⊆ inside l := sI.trans sdiff_subset
  have di : Disjoint (P ∪ E) I := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sI hy)).2 hx
  have xi : Disjoint (exterior F) I := by
    apply disjoint_left.mpr
    intro z hz hi
    have t := (mem_filter.mp (si hi)).2
    have r := (mem_filter.mp hz).2
    omega
  have sb := union_subset (union_subset ps (s.trans inter_subset_right))
    (si.trans (filter_subset _ _))
  have sp : P ⊆ P ∪ E ∪ I := (subset_union_left ..).trans (subset_union_left ..)
  refine ⟨_,sb,sp,?_,?_,?_⟩
  · rw [card_union_of_disjoint di,g,cI]
    omega
  · rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp xi,union_empty,
      inter_union_distrib_left,inter_eq_right.mpr (s.trans inter_subset_left),
      card_union_of_disjoint (d.mono_left inter_subset_right),cE]
  have z : conic F ∩ (P ∪ E ∪ I)=conic F ∩ linePoints l :=
    Subset.antisymm (inter_subset_inter (Subset.refl _) sb)
      (subset_inter inter_subset_left (pe.trans sp))
  rwa [z,← as_inter]

end Larger.Inverse

end OddSecants
