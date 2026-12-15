import TriplePick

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

structure Family (R : Finset (PG F)) : Prop where
  ext : R ⊆ exterior F
  pair : ∀ p ∈ R, ∀ r ∈ R,p ≠ r → linked p r
  arc : Arc R

structure Pool (R A : Finset (PG F)) : Prop where
  family : Family R
  candidates : A ⊆ exterior F
  join : ∀ p ∈ A, ∀ r ∈ R, linked p r
  clear : ∀ p ∈ A, ∀ l, Inc l p → multiplicity R l ≤ 1

omit [Fintype F] in
theorem mult_insert (hn : p ∉ R) (l : PG F) :
    multiplicity (insert p R) l = multiplicity R l + if Inc l p then 1 else 0 := by
  rw [multiplicity,multiplicity,card_filter,card_filter,sum_insert hn,add_comm]

theorem Pool.enlarge (h : Pool R A) (hp : p ∈ A) : Family (insert p R) := by
  have n : p ∉ R := fun e => (h.join _ hp p e).1 rfl
  refine ⟨insert_subset (h.candidates hp) h.family.ext,?_,?_⟩
  · intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|hx'
    · exact h.join _ hp _ ((mem_insert.mp hy).resolve_left ne.symm)
    rcases mem_insert.mp hy with rfl|hy'
    · exact (h.join _ hp _ hx').swap
    exact h.family.pair _ hx' _ hy' ne
  intro l
  rw [mult_insert n]
  split
  · rename_i hl;have := h.clear p hp l hl;omega
  rw [add_zero];exact h.family.arc l

theorem Pool.step (ht : (2:F) ≠ 0) (h : Pool R A) (hn : A.Nonempty) :
    ∃ R' C : Finset (PG F), Pool R' C ∧ R'.card = R.card+1 ∧
      A.card ≤ 2*C.card + (R.card+2)*(Fintype.card F+1) := by
  obtain ⟨p,hp,v⟩ := valence_big ht h.candidates hn
  obtain ⟨B,hb,safe⟩ := chord_budget ht h.candidates R p (h.join _ hp)
  let C := neighbors p A \ B
  have n : p ∉ R := fun e => (h.join _ hp p e).1 rfl
  have aux (y) (hy : y ∈ C) : y ∈ A ∧ linked p y ∧ y ∉ B := by
    unfold C at hy
    rw [mem_sdiff,neighbors,mem_filter] at hy
    exact ⟨hy.1.1,hy.1.2,hy.2⟩
  refine ⟨insert p R,C,⟨h.enlarge hp,fun y hy => h.candidates (aux y hy).1,?_,?_⟩,
    card_insert_of_not_mem n,?_⟩
  · intro y hy x hx
    rcases mem_insert.mp hx with rfl|hx'
    · exact (aux y hy).2.1.swap
    exact h.join _ (aux y hy).1 x hx'
  · intro y hy l ly
    have u := aux y hy
    rw [mult_insert n]
    split
    · rename_i lp
      have e : R.filter (Inc l) = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro x hx
        exact safe _ u.1 u.2.2 _ (mem_filter.mp hx).1 l lp (mem_filter.mp hx).2 ly
      rw [multiplicity,e,card_empty]
    rw [add_zero];exact h.clear _ u.1 _ ly
  have hh : (neighbors p A).card ≤ C.card + B.card := card_le_card_sdiff_add_card
  nlinarith

end Larger

end OddSecants
