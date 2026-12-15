import TripleLeast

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

theorem Eligible.isArc (e : Eligible A R) : Arc R := by
  intro l
  by_contra! k
  obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := two_lt_card.mp k
  simp only [mem_filter] at hp hq hr
  exact e.arc _ hp.1 _ hq.1 _ hr.1 pq pr qr l (inc_swap.mp hp.2)
    (inc_swap.mp hq.2) (inc_swap.mp hr.2)

omit [Fintype F] in
theorem multi_union (d : Disjoint A B) (l : PG F) :
    multiplicity (A ∪ B) l = multiplicity A l + multiplicity B l := by
  rw [multiplicity,filter_union]
  exact card_union_of_disjoint (d.mono (filter_subset _ _) (filter_subset _ _))

theorem Eligible.family (e : Eligible (conic F) R) (d : Disjoint (conic F) R)
    (ok : ∀ l, multiplicity (conic F ∪ R) l ≤ 3) : Family R := by
  refine ⟨fun p hp => ext_mem.mpr (e.two p hp),?_,e.isArc⟩
  intro p hp q hq ne
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (linePoints p ∩ linePoints q).card by
    rw [lines_inter ne];decide)
  simp only [mem_inter,mem_line] at hl
  have a := inc_swap.mp hl.1
  have b := inc_swap.mp hl.2
  refine ⟨ne,l,empty_mem.mpr ?_,a,b⟩
  have v : 1 < multiplicity R l := one_lt_card.mpr
    ⟨p,mem_filter.mpr ⟨hp,a⟩,q,mem_filter.mpr ⟨hq,b⟩,ne⟩
  have t := ok l
  rw [multi_union d] at t
  by_contra! u
  apply e.separate p hp q hq ne l hl.1 hl.2
  simp [oddSecants,show multiplicity (conic F) l = 1 by omega]

theorem triple_models {a : ℕ} (ha : 1 ≤ a) (hq : RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F)) :
    S.card = Fintype.card F+1+a ∧ 2*triples S = a*(Fintype.card F-1) ↔
      ∃ (T : Projectivity F) (R : Finset (PG F)), R.card = a ∧
        Family R ∧ S.image T.act = conic F ∪ R := by
  constructor
  · rintro ⟨sz,k⟩
    obtain ⟨m,b⟩ := (triple_exact ha (.inr hq) h S sz).mp k
    obtain ⟨T,R,hr,d,e,w⟩ := (equality ha hq h S).mp ⟨sz,m⟩
    refine ⟨T,R,hr,e.family d ?_,w⟩
    intro l
    rw [← w,T.multi]
    exact b _
  rintro ⟨T,R,hr,f,w⟩
  have c := f.realize (odd_char h)
  rw [← w,card_image_of_injective _ T.act_inj,T.triple_invariant,hr] at c
  exact c

end Larger

end OddSecants
