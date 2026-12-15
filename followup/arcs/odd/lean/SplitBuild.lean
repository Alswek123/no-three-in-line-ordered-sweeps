import SplitNormalize
import SplitSlope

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
variable {D : Finset (PG F)}

theorem hub_directions (ht : (2:F) ≠ 0) (U V : Finset F) (uc : U.card=3) (vc : V.card=3)
    (rule : ∀ m ∈ V,centre U m) :
    Hub (U.image parab) (V.image direction) (infinity F) := by
  have sub : U.image parab ⊆ conic F := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have onl : V.image direction ⊆ linePoints (infinity F) := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    simp [mem_line,direction]
  have bc := (card_image_of_injective _ direction_inj).trans vc
  refine ⟨sub,(card_image_of_injective _ parab_inj).trans uc,?_,bc,onl,?_⟩
  · apply disjoint_left.mpr
    intro x hx hv
    obtain ⟨m,_,rfl⟩ := mem_image.mp hv
    simp [conic,direction,parab] at hx
  ext l
  rw [mem_inter,mem_singleton,arc_remove sub,linear,mem_symmDiff]
  constructor
  · rintro ⟨a,b⟩
    rcases line_cases l with rfl|⟨⟨s,y⟩,rfl⟩
    · rfl
    have pos : 0 < multiplicity (V.image direction) (affine (s,y)) := by
      rw [oddSecants,mem_filter,Nat.odd_iff] at b
      omega
    obtain ⟨p,hp⟩ := card_pos.mp
      (pos : 0 < ((V.image direction).filter (Inc (affine (s,y)))).card)
    obtain ⟨t,x⟩ := mem_filter.mp hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp t
    rw [direction,affine_inf] at x
    change s=some m at x
    subst s
    have z := (sign_iff ht U m).mpr (rule m hm) y
    tauto
  rintro rfl
  have a : infinity F ∈ oddSecants (conic F) := by rw [odd_conic ht];simp
  have no : infinity F ∉ oddSecants (U.image parab) := by
    have v : Disjoint (U.image parab) (linePoints (infinity F)) := by
      apply disjoint_left.mpr
      intro p hp t
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      exact infinity_inl _ (mem_line.mp t)
    rw [oddSecants,mem_filter,as_inter,disjoint_iff_inter_eq_empty.mp v,card_empty]
    simp
  refine ⟨Or.inl ⟨a,no⟩,?_⟩
  rw [oddSecants,mem_filter,and_iff_right (mem_univ _),on_axis onl,bc]
  decide

omit [Fintype F] in
theorem in_three (ht : (2:F) ≠ 0) (ch : (3:F)=0) :
    ∃ U : Finset F, U.card=3 ∧ ∀ m ∈ U, centre U m := by
  let U : Finset F := {0,1,-1}
  have ne : (1:F) ≠ -1 := by intro e;apply ht;linear_combination e
  refine ⟨U,?_,?_⟩
  · exact card_eq_three.mpr ⟨0,1,-1,zero_ne_one,by simp,ne,rfl⟩
  have u : (1:F)+1=-1 := by linear_combination ch
  have v : (-1:F)-1=1 := by linear_combination -ch
  have add (m : F) (hm : m ∈ U) (x : F) (hx : x ∈ U) : m-x ∈ U := by
    simp only [U,mem_insert,mem_singleton] at hm hx ⊢
    rcases hm with rfl|rfl|rfl <;> rcases hx with rfl|rfl|rfl <;> simp [sub_neg_eq_add,u,v]
  intro m hm
  have n : m/2=0-m := by rw [div_eq_iff ht];linear_combination m*ch
  exact ⟨by rw [n];exact add 0 (by simp [U]) m hm,add m hm⟩

end Larger.Inverse

end OddSecants
