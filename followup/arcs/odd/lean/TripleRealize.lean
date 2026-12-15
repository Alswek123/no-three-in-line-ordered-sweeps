import TripleFamily

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R : Finset (PG F)}

theorem Family.eligible (h : Family R) : Eligible (conic F) R := by
  constructor
  · exact fun _ hp => ext_mem.mp (h.ext hp)
  · intro p hp q hq ne l lp lq
    have e := empty_mem.mp ((h.pair p hp q hq ne).join (inc_swap.mp lp) (inc_swap.mp lq))
    simp [oddSecants,e]
  intro p hp q hq r hr pq pr qr l lp lq lr
  have s : ({p,q,r} : Finset (PG F)) ⊆ R.filter (Inc l) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨hp,inc_swap.mp lp⟩
    · exact mem_filter.mpr ⟨hq,inc_swap.mp lq⟩
    exact mem_filter.mpr ⟨hr,inc_swap.mp lr⟩
  have n := (card_le_card s).trans (h.arc l)
  simp [pq,pr,qr] at n

theorem Family.disjoint (ht : (2:F) ≠ 0) (h : Family R) :
    Disjoint (conic F) R :=
  disjoint_left.mpr (fun _ hp hr => (ext_pencil ht (h.ext hr)).1 hp)

theorem Family.small (ht : (2:F) ≠ 0) (h : Family R) (l : PG F) :
    multiplicity (conic F ∪ R) l ≤ 3 := by
  have e : multiplicity (conic F ∪ R) l ≤ multiplicity (conic F) l + multiplicity R l := by
    rw [multiplicity,filter_union]
    exact card_union_le _ _
  have t := h.arc l
  have u := arc_conic ht l
  by_cases b : 1 < multiplicity R l
  · obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp b
    have emp := empty_mem.mp ((h.pair _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1 pq).join
      (mem_filter.mp hp).2 (mem_filter.mp hq).2)
    omega
  omega

theorem Family.realize (ht : (2:F) ≠ 0) (h : Family R) :
    (conic F ∪ R).card = Fintype.card F + 1 + R.card ∧
    2 * triples (conic F ∪ R) = R.card * (Fintype.card F-1) := by
  have dis := h.disjoint ht
  have hd : conic F ∆ R = conic F ∪ R := by
    ext p
    rw [mem_symmDiff,mem_union]
    have e : p ∈ conic F → p ∉ R := fun h => disjoint_left.mp dis h
    tauto
  have sz : (conic F ∪ R).card = Fintype.card F+1+R.card := by
    rw [card_union_of_disjoint dis,conic_size]
  have e := h.eligible.tight
  rw [Tight,hd,odd_conic_card ht] at e
  have b := (triple_global _).2.mpr (h.small ht)
  rw [sz] at b
  have := Fintype.one_lt_card (α:=F)
  have k : Fintype.card F-1+1 = Fintype.card F := by omega
  exact ⟨sz,by nlinarith⟩

end Larger

end OddSecants
