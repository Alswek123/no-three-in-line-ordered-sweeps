import FlankLine
import FlankFlags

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

def axisPoint (l x : PG F) : PG F :=
  if h : l=x then l else Classical.choose (card_eq_one.mp (lines_inter h))

theorem axis_spec (ne : l ≠ x) :
    linePoints l ∩ linePoints x={axisPoint l x} := by
  rw [axisPoint,dif_neg ne]
  exact Classical.choose_spec (card_eq_one.mp (lines_inter ne))

theorem axis_mem (ne : l ≠ x) : axisPoint l x ∈ linePoints l ∩ linePoints x := by
  rw [axis_spec ne]
  exact mem_singleton_self _

theorem axis_eq (ne : l ≠ x) (ha : p ∈ linePoints l) (hb : p ∈ linePoints x) :
    p=axisPoint l x := by
  have g := mem_inter.mpr ⟨ha,hb⟩
  rwa [axis_spec ne,mem_singleton] at g

def shadow (A : Finset (PG F)) (l : PG F) := (rays A).image (axisPoint l)

theorem avoid_ray (off : multiplicity A l=0) (hx : x ∈ rays A) : l ≠ x := by
  intro e
  subst x
  rw [mem_rays,off] at hx
  omega

theorem shadow_sub (off : multiplicity A l=0) : shadow A l ⊆ linePoints l := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact (mem_inter.mp (axis_mem (avoid_ray off hx))).1

theorem shadow_charge (off : multiplicity A l=0) (sub : B ⊆ linePoints l) :
    (exterior F ∩ shadow A l).card ≤ (exterior F ∩ B).card+(missed A B).card := by
  have t : exterior F ∩ shadow A l ⊆ (exterior F ∩ B) ∪ (missed A B).image (axisPoint l) := by
    intro p hp
    obtain ⟨he,hs⟩ := mem_inter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    by_cases hc : multiplicity B x=0
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,hc⟩))
    rw [as_inter] at hc
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨hb,hi⟩ := mem_inter.mp hz
    rw [axis_eq (avoid_ray off hx) (sub hb) hi] at hb
    exact mem_union_left _ (mem_inter.mpr ⟨he,hb⟩)
  exact (card_le_card t).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))

theorem shadow_paid (off : multiplicity A l=0) (sb : shadow A l ⊆ B) :
    (missed A B).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨g,m⟩ := mem_filter.mp hx
  have e := (mem_inter.mp (axis_mem (avoid_ray off g))).2
  have i : axisPoint l x ∈ B := sb (mem_image_of_mem _ g)
  rw [as_inter] at m
  have w : 0 < (B ∩ linePoints x).card := card_pos.mpr ⟨_,mem_inter.mpr ⟨i,e⟩⟩
  omega

end Larger.Inverse

end OddSecants
