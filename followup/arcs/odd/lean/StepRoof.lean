import StepQuadratic
import StepCeiling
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

theorem even_le (R : Finset (PG F)) (he : Even R.card) :
    (oddSecants R).card ≤ R.card*Fintype.card F := by
  by_cases h : 2 ≤ R.card
  · exact (pencil_bound R he h).1
  have e := incidence R
  rw [Nat.even_iff] at he
  rw [show R.card=0 by omega,zero_mul] at e ⊢
  exact e

theorem roof (h : Odd (Fintype.card F)) (R : Finset (PG F)) (he : Even R.card) :
    (oddSecants (conic F ∆ R)).card + 2*(conic F ∩ R).card ≤
      Fintype.card F+1+R.card*Fintype.card F := by
  have a (x : ℕ) : 2*x ≤ x^2+x%2 := by
    by_cases s : 2 ≤ x
    · nlinarith [Nat.zero_le (x%2)]
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> decide
  exact le_trans (by have := a (conic F ∩ R).card;omega) (quadratic h R he)

theorem at_level {d : ℕ} (h : Odd (Fintype.card F)) (he : Even d)
    (S : Finset (PG F)) (T : Projectivity F)
    (e : (conic F ∆ S.image T.act).card=d) :
    (d+2)*(Fintype.card F+1) ≤ (oddSecants S).card+S.card+d*(d+2) ∧
    (oddSecants S).card+d ≤ S.card+d*Fintype.card F ∧
    (oddSecants S).card ≤ (d+1)*Fintype.card F+1 ∧
    S.card ≤ Fintype.card F+1+d := by
  have a := (by_distance (odd_char h) (S.image T.act)).1
  rw [e,T.invariant,card_image_of_injective _ T.act_inj] at a
  have b := roof h (conic F ∆ S.image T.act) (by rw [e];exact he)
  have c := delta_size (conic F) (conic F ∆ S.image T.act)
  rw [symmDiff_symmDiff_cancel_left,T.invariant,e] at b
  rw [symmDiff_symmDiff_cancel_left,card_image_of_injective _ T.act_inj,e,conic_size] at c
  rw [add_mul d 1,one_mul]
  exact ⟨a,by omega,by omega,by omega⟩

end Larger.Inverse

end OddSecants
