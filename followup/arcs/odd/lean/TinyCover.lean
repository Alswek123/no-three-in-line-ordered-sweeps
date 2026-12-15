import TinyCost

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}
variable {a c d e r : PG F}

theorem cover_eq (S : Finset (PG F)) :
    S = cleaners S ∪ (heavy S).biUnion (pts S) := by
  ext p
  simp only [mem_union,cleaners_mem,clean,mem_biUnion,heavy_mem,pts_mem]
  constructor
  · intro hp
    by_cases g : ∀ l, Inc l p → multiplicity S l ≤ 2
    · exact .inl ⟨hp,g⟩
    push_neg at g
    obtain ⟨l,il,u⟩ := g
    exact .inr ⟨l,u,hp,il⟩
  rintro (⟨h,_⟩|⟨_,_,h,_⟩) <;> exact h

theorem cover_size (S : Finset (PG F)) :
    S.card = (cleaners S).card + ((heavy S).biUnion (pts S)).card := by
  have d : Disjoint (cleaners S) ((heavy S).biUnion (pts S)) := by
    apply disjoint_left.mpr
    intro p hp h
    obtain ⟨l,hl,e⟩ := mem_biUnion.mp h
    exact not_lt_of_ge ((cleaners_mem.mp hp).2 l (pts_mem.mp e).2) (heavy_mem.mp hl)
  exact (congrArg Finset.card (cover_eq S)).trans (card_union_of_disjoint d)

theorem overlap (S : Finset (PG F)) (ac : a ≠ c) :
    (pts S a ∩ pts S c).card ≤ 1 := by
  apply card_le_one.mpr
  simp only [mem_inter,pts_mem]
  exact fun _ h _ k => unique ac h.1.2 h.2.2 k.1.2 k.2.2

theorem cover3 (h : Opt S) (w : heavy S = {a,c,d}) :
    Fintype.card F + 2 + (pts S a ∩ pts S c).card +
      ((pts S a ∪ pts S c) ∩ pts S d).card =
      (cleaners S).card + multiplicity S a + multiplicity S c + multiplicity S d := by
  have u := cover_size S
  rw [h.2.1,w] at u
  simp only [biUnion_insert,singleton_biUnion,← union_assoc] at u
  have x := card_union_add_card_inter (pts S a) (pts S c)
  have y := card_union_add_card_inter (pts S a ∪ pts S c) (pts S d)
  rw [pts_card,pts_card] at x
  rw [pts_card] at y
  omega

theorem solos_of_disjoint (w : heavy S = {a,c,d}) (ha : multiplicity S a = 3)
    (ac : Disjoint (pts S a) (pts S c)) (ad : Disjoint (pts S a) (pts S d))
    (hp : p ∈ pts S a) : Solo S a p := by
  refine ⟨hp,ha,?_⟩
  intro l hl i
  have h := heavy_mem.mpr hl
  rw [w] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · rfl
  · exact (disjoint_left.mp ac hp (pts_mem.mpr ⟨(pts_mem.mp hp).1,i⟩)).elim
  exact (disjoint_left.mp ad hp (pts_mem.mpr ⟨(pts_mem.mp hp).1,i⟩)).elim

end Small

end OddSecants
