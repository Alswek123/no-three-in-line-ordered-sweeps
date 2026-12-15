import StepContact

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

/-- Points of a line lying on no tangent to the standard conic. -/
def inside (l : PG F) := (linePoints l).filter (fun p => multiplicity (oddSecants (conic F)) p=0)

theorem inside_off (ht : (2:F) ≠ 0) (hp : p ∈ inside l) : p ∉ conic F := by
  intro e
  have i := (mem_filter.mp hp).2
  rw [as_inter,tangent_one ht e] at i
  contradiction

theorem inside_count (h : Odd (Fintype.card F)) (hl : multiplicity (conic F) l=2) :
    2*(inside l).card+2=Fintype.card F+1 := by
  have nt : l ∉ oddSecants (conic F) := by
    simp [oddSecants,hl,Nat.odd_iff]
  have a : Arc (oddSecants (conic F)) := by
    intro p
    rw [as_inter]
    exact conic_sparse (odd_char h) p
  have ec : Even (conic F).card := by
    rw [conic_size,Nat.even_iff]
    rw [Nat.odd_iff] at h
    omega
  have m := arc_tallies a (linePoints l)
  rw [pinned,if_neg nt,odd_conic_card (odd_char h),inverse h ec,line_card,inter_comm _ (conic F),
    ← as_inter,hl] at m
  unfold inside
  omega

theorem secant_exists (h : Odd (Fintype.card F)) :
    ∃ l : PG F, multiplicity (conic F) l=2 := by
  by_contra! bad
  have le (l : PG F) (_ : l ∈ (univ : Finset (PG F))) :
      multiplicity (conic F) l ^ 2 ≤ multiplicity (conic F) l := by
    have a := arc_conic (odd_char h) l
    have b := bad l
    rcases (show multiplicity (conic F) l=0 ∨ multiplicity (conic F) l=1 by omega)
      with t|t <;> rw [t] <;> decide
  have i := sum_le_sum le
  rw [second_moment,first_moment,conic_size] at i
  have := Fintype.one_lt_card (α:=F)
  nlinarith

theorem inside_exists (h : Odd (Fintype.card F)) :
    ∃ p : PG F, p ∉ conic F ∧ (oddSecants (conic F) ∩ linePoints p).card=0 := by
  obtain ⟨l,t⟩ := secant_exists h
  have e := inside_count h t
  have := Fintype.one_lt_card (α:=F)
  obtain ⟨p,b⟩ := card_pos.mp (show 0 < (inside l).card by omega)
  exact ⟨p,inside_off (odd_char h) b,by rw [← as_inter];exact (mem_filter.mp b).2⟩

end Larger.Inverse

end OddSecants
