import StepProximity
import StepArithmetic
import StepDistance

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

def Close (t : ℕ) (S : Finset (PG F)) :=
  ∃ T : Projectivity F, (conic F ∆ S.image T.act).card ≤ t

theorem reach {d t : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F)) (ht : t ≤ d)
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (l : Fintype.card F+3 ≤ S.card+d) (u : S.card ≤ Fintype.card F+1+d)
    (ho : (oddSecants S).card ≤ (t+1)*(Fintype.card F+1)) :
    Close t S := by
  have w := Nat.mul_le_mul_right (Fintype.card F+1) (Nat.add_le_add_right ht 1)
  obtain ⟨T,hT⟩ := near hd hq h S l u (ho.trans w)
  refine ⟨T,strict_cap hd hq ht hT ?_⟩
  have b := toggle_bound (conic_sparse (odd_char h)) (conic F ∆ S.image T.act)
  rw [symmDiff_symmDiff_cancel_left,odd_conic_card (odd_char h),T.invariant] at b
  exact b.trans (Nat.add_le_add_right ho _)

theorem close_le {d : ℕ} (h : Odd (Fintype.card F)) (hc : Close d S) :
    (oddSecants S).card ≤ (d+1)*(Fintype.card F+1) := by
  obtain ⟨T,t⟩ := hc
  have b := smooth (conic F) (conic F ∆ S.image T.act)
  rw [symmDiff_symmDiff_cancel_left,odd_conic_card (odd_char h),T.invariant] at b
  rw [add_mul,one_mul,add_comm (d*_)]
  exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ t) _)

/-- For the entire indicated range, the low-weight sets are the small sets
and the sets at small symmetric-difference distance from a conic. -/
theorem stability {t d : ℕ} (ht : t+2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (u : S.card ≤ Fintype.card F+1+d) :
    (oddSecants S).card ≤ (t+1)*(Fintype.card F+1) ↔ S.card ≤ t+1 ∨ Close t S := by
  constructor
  · intro ho
    by_cases b : S.card ≤ t+1
    · exact Or.inl b
    have hd : 2 ≤ d := by omega
    apply Or.inr
    apply reach hd hq (by omega) h S _ u ho
    by_contra! hl
    have f : Wide t (Fintype.card F) := by
      unfold Wide at *
      obtain ⟨k,he⟩ := Nat.exists_eq_add_of_le ht
      subst d
      nlinarith
    by_cases pos : 2 ≤ t
    · have m := small_or_large pos f (show t+2 ≤ S.card by omega) (by omega)
      have a := arcs S
      omega
    have e := wide_le hd hq
    have hi : S.card+t ≤ Fintype.card F := by omega
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show t+2 ≤ S.card by omega)
    have a := arcs S
    rw [hx] at hi a
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;>
      nlinarith [Nat.mul_le_mul_left x hi]
  rintro (b|c)
  · exact (incidence S).trans (Nat.mul_le_mul_right _ b)
  exact close_le h c

end Larger.Inverse

end OddSecants
