import TinyThree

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

theorem seven_triples (h : Opt S) (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (w : heavy S = {a,c,d}) (ha : multiplicity S a = 3) (hc : multiplicity S c = 3)
    (q : Fintype.card F = 7) (hd : multiplicity S d = 3) : Hub S ∨ Split S := by
  by_cases dis : Disjoint (pts S a) (pts S c)
  · exact .inr (separate_triples h ac ad cd w ha hc (.inl ⟨q,hd⟩) dis)
  by_cases off : Disjoint (pts S a) (pts S d)
  · have e : heavy S = {a,d,c} := by rw [w];ext;simp only [mem_insert,mem_singleton];tauto
    exact .inr (separate_triples h ad ac cd.symm e ha hd (.inl ⟨q,hc⟩) off)
  by_cases out : Disjoint (pts S c) (pts S d)
  · have e : heavy S = {c,d,a} := by rw [w];ext;simp only [mem_insert,mem_singleton];tauto
    exact .inr (separate_triples h cd ac.symm ad.symm e hc hd (.inl ⟨q,ha⟩) out)
  obtain ⟨p,pa,pc⟩ := not_disjoint_iff.mp dis
  obtain ⟨x,xa,xd⟩ := not_disjoint_iff.mp off
  obtain ⟨y,yc,yd⟩ := not_disjoint_iff.mp out
  have eq : x = y := by
    by_contra ne
    have u := cover3 h w
    have pos := card_pos.mpr (show (pts S a ∩ pts S c).Nonempty from ⟨p,mem_inter.mpr ⟨pa,pc⟩⟩)
    have t : 1 < ((pts S a ∪ pts S c) ∩ pts S d).card :=
      one_lt_card.mpr ⟨x,mem_inter.mpr ⟨mem_union_left _ xa,xd⟩,
        y,mem_inter.mpr ⟨mem_union_right _ yc,yd⟩,ne⟩
    have := h.clean
    omega
  subst y
  left
  refine ⟨x,(pts_mem.mp xa).1,fun l hl => ?_⟩
  have r := heavy_mem.mpr hl
  rw [w] at r
  simp only [mem_insert,mem_singleton] at r
  rcases r with rfl|rfl|rfl
  · exact ⟨ha,(pts_mem.mp xa).2⟩
  · exact ⟨hc,(pts_mem.mp yc).2⟩
  exact ⟨hd,(pts_mem.mp xd).2⟩

theorem nine_triples (h : Opt S) (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (w : heavy S = {a,c,d}) (ha : multiplicity S a = 3) (hc : multiplicity S c = 3)
    (q : Fintype.card F = 9) (hd : multiplicity S d = 4) : False := by
  by_cases dis : Disjoint (pts S a) (pts S c)
  · have := (separate_triples h ac ad cd w ha hc (.inr ⟨q,hd⟩) dis).1
    omega
  obtain ⟨p,pa,pc⟩ := not_disjoint_iff.mp dis
  exact nine_join h ac ad cd w ha hc q hd pa pc

end Small

end OddSecants
