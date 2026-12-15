import LargeEligible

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

theorem Tight.pop (h : Tight A (insert p B)) (ha : Sparse A) (hp : p ∉ B) :
    Tight A B ∧ (oddSecants (A ∆ B) ∩ linePoints p).card = B.card+2 := by
  have m := toggled_meet ha hp
  have t := toggle_bound ha B
  have e := delta_size (oddSecants (A ∆ B)) (linePoints p)
  rw [line_card] at e
  unfold Tight at h ⊢
  rw [odd_extend _ hp,card_insert_of_not_mem hp] at h
  constructor <;> nlinarith

theorem Tight.minus (h : Tight A R) (ha : Sparse A) (B : Finset (PG F)) :
    Tight A (R \ B) := by
  induction B using Finset.induction_on with
  | empty => simpa using h
  | @insert p B hp ih =>
    have e : R \ insert p B = (R \ B).erase p := by
      ext x
      simp only [mem_sdiff,mem_insert,mem_erase];tauto
    rw [e]
    by_cases h' : p ∈ R \ B
    · have ht : Tight A (insert p ((R \ B).erase p)) := by rw [insert_erase h'];exact ih
      exact (ht.pop ha (by simp)).1
    rw [erase_eq_of_not_mem h'];exact ih

theorem Tight.sub (h : Tight A R) (ha : Sparse A) (hs : B ⊆ R) : Tight A B := by
  have eq : R \ (R \ B) = B := by
    ext x
    simp only [mem_sdiff]
    have hx : x ∈ B → x ∈ R := fun h => hs h
    tauto
  exact eq ▸ h.minus ha (R \ B)

theorem Tight.no_overlap (h : Tight A R) (ha : Sparse A) (hs : B ⊆ R)
    (hp : p ∈ R) (hq : x ∈ R) (ne : p ≠ x) (pb : p ∉ B) (qb : x ∉ B)
    (il : Inc p l) (jl : Inc x l) : l ∉ oddSecants (A ∆ B) := by
  have ht : Tight A (insert p (insert x B)) :=
    h.sub ha (insert_subset hp (insert_subset hq hs))
  have e := (ht.pop ha (by simp [ne,pb])).2
  rw [odd_extend A qb,delta_inter,card_insert_of_not_mem qb] at e
  have d := delta_size (oddSecants (A ∆ B) ∩ linePoints p) (linePoints x ∩ linePoints p)
  rw [lines_inter ne.symm] at d
  have := toggled_meet ha pb
  intro hl
  have h1 : 0 < ((oddSecants (A ∆ B) ∩ linePoints p) ∩ (linePoints x ∩ linePoints p)).card :=
    card_pos.mpr ⟨l,by simp [mem_line,hl,il,jl]⟩
  omega

theorem Tight.eligible (h : Tight A R) (ha : Sparse A) : Eligible A R := by
  have sep (p) (hp : p ∈ R) (q) (hq : q ∈ R) (ne : p ≠ q)
      (l) (il : Inc p l) (jl : Inc q l) : l ∉ oddSecants A := by
    simpa using h.no_overlap ha (empty_subset _) hp hq ne (by simp) (by simp) il jl
  refine ⟨?_,sep,?_⟩
  · intro p hp
    have ht : Tight A (insert p ∅) := h.sub ha (insert_subset hp (empty_subset _))
    simpa using (ht.pop ha (by simp)).2
  intro p hp q hq r hr pq pr qr l pi qi ri
  have e := h.no_overlap ha (singleton_subset_iff.mpr hr) hp hq pq
    (by simp [pr]) (by simp [qr]) pi qi
  apply e
  rw [odd_toggle,mem_symmDiff,mem_line]
  exact Or.inr ⟨ri,sep p hp q hq pq l pi qi⟩

end Larger

end OddSecants
