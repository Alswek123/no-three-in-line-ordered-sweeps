import TinyTranslate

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

structure Sides (S : Finset (PG F)) (a c d : PG F) : Prop where
  q : Fintype.card F = 7
  size : S.card = 9
  ac : a ≠ c
  ad : a ≠ d
  cd : c ≠ d
  lines : heavy S = {a,c,d}
  ca : (pts S a).card = 3
  cc : (pts S c).card = 3
  cd' : (pts S d).card = 3
  ab0 : Disjoint (pts S a) (pts S c)
  ac0 : Disjoint (pts S a) (pts S d)
  bc0 : Disjoint (pts S c) (pts S d)

theorem Split.sides (h : Split S) (sz : S.card = Fintype.card F+2) :
    ∃ a c d, Sides S a c d := by
  obtain ⟨q,a,c,d,ac,ad,cd,w,A,B,D,ab,ac',bc⟩ := h
  exact ⟨a,c,d,q,by omega,ac,ad,cd,w,A,B,D,ab,ac',bc⟩

theorem Sides.cover (h : Sides S a c d) : S = pts S a ∪ pts S c ∪ pts S d := by
  symm
  apply eq_of_subset_of_card_le
  · exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h.ac0,h.bc0⟩),
    card_union_of_disjoint h.ab0,h.ca,h.cc,h.cd',h.size]

theorem Sides.no_cross (h : Sides S a c d)
    (hp : p ∈ pts S a) (hx : x ∈ pts S c) (hy : y ∈ pts S d)
    (ip : Inc l p) (ix : Inc l x) (iy : Inc l y) : False := by
  have px : p ≠ x := fun e => disjoint_left.mp h.ab0 (e ▸ hp) hx
  have py : p ≠ y := fun e => disjoint_left.mp h.ac0 (e ▸ hp) hy
  have xy : x ≠ y := fun e => disjoint_left.mp h.bc0 (e ▸ hx) hy
  have r : 3 ≤ multiplicity S l :=
    two_lt_card.mpr ⟨p,mem_filter.mpr ⟨(pts_mem.mp hp).1,ip⟩,
      x,mem_filter.mpr ⟨(pts_mem.mp hx).1,ix⟩,y,mem_filter.mpr ⟨(pts_mem.mp hy).1,iy⟩,px,py,xy⟩
  have g := heavy_mem.mpr r
  rw [h.lines] at g
  simp only [mem_insert,mem_singleton] at g
  rcases g with rfl|rfl|rfl
  · exact disjoint_left.mp h.ab0 (pts_mem.mpr ⟨(pts_mem.mp hx).1,ix⟩) hx
  · exact disjoint_left.mp h.ab0 hp (pts_mem.mpr ⟨(pts_mem.mp hp).1,ip⟩)
  exact disjoint_left.mp h.ac0 hp (pts_mem.mpr ⟨(pts_mem.mp hp).1,ip⟩)

theorem Sides.no_image (h : Sides S a c d) (T : Projectivity F)
    (hp : p ∈ (pts S a).image T.act) (hx : x ∈ (pts S c).image T.act)
    (hy : y ∈ (pts S d).image T.act)
    (ip : Inc l p) (ix : Inc l x) (iy : Inc l y) : False := by
  obtain ⟨_,hp',rfl⟩ := mem_image.mp hp
  obtain ⟨_,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨_,hy',rfl⟩ := mem_image.mp hy
  exact h.no_cross hp' hx' hy' ((T.inc _ _).mpr ip) ((T.inc _ _).mpr ix) ((T.inc _ _).mpr iy)

end Small

end OddSecants
