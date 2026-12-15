import StepStability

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

/-- A sharp bound on the sum of the two weights, in the indicated interval. -/
theorem frontier {d : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (l : Fintype.card F+3 ≤ S.card+d) (u : S.card ≤ Fintype.card F+1+d)
    (lo : d*(Fintype.card F+1) < (oddSecants S).card) :
    (d+2)*(Fintype.card F+1-d) ≤ (oddSecants S).card+S.card ∧
    ((d+2)*(Fintype.card F+1-d) = (oddSecants S).card+S.card ↔
      ∃ T : Projectivity F, (conic F ∆ S.image T.act).card=d ∧
        Clean (conic F ∆ S.image T.act)) := by
  have e := wide_le hd hq
  have z : Fintype.card F+1-d+d=Fintype.card F+1 := by omega
  have m : (d+2)*(Fintype.card F+1-d)+d*(d+2)=(d+2)*(Fintype.card F+1) := by
    rw [mul_comm d (d+2),← mul_add,z]
  have g (T : Projectivity F) (k : (conic F ∆ S.image T.act).card=d) :
      (d+2)*(Fintype.card F+1-d) ≤ (oddSecants S).card+S.card ∧
      ((d+2)*(Fintype.card F+1-d)=(oddSecants S).card+S.card ↔
      Clean (conic F ∆ S.image T.act)) := by
    have b := by_distance (odd_char h) (S.image T.act)
    rw [k,T.invariant,card_image_of_injective _ T.act_inj,← m] at b
    simpa only [add_le_add_iff_right,add_left_inj] using b
  have aux : (oddSecants S).card ≤ (d+1)*(Fintype.card F+1) →
      ∃ T : Projectivity F, (conic F ∆ S.image T.act).card=d := by
    intro ho
    obtain ⟨T,ht⟩ := reach hd hq (le_refl d) h S l u ho
    refine ⟨T,le_antisymm ht ?_⟩
    by_contra! lt
    have b := smooth (conic F) (conic F ∆ S.image T.act)
    rw [symmDiff_symmDiff_cancel_left,odd_conic_card (odd_char h),T.invariant] at b
    have t := Nat.mul_le_mul_right (Fintype.card F+1)
      (show (conic F ∆ S.image T.act).card+1 ≤ d by omega)
    nlinarith
  have gap : (d+2)*(Fintype.card F+1-d) < (d+1)*(Fintype.card F+1)+S.card := by
    nlinarith only [m,l,hd,show 0 ≤ d*d by omega]
  constructor
  · by_cases high : (oddSecants S).card ≤ (d+1)*(Fintype.card F+1)
    · obtain ⟨T,t⟩ := aux high
      exact (g T t).1
    omega
  constructor
  · intro eq
    obtain ⟨T,t⟩ := aux (by omega)
    exact ⟨T,t,(g T t).2.mp eq⟩
  rintro ⟨T,t,c⟩
  exact (g T t).2.mpr c

end Larger.Inverse

end OddSecants
