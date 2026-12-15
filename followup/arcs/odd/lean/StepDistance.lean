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

/-- These are the conditions for the lower envelope at a given distance.
The changed points form an arc. Each changed off-conic point is external,
and the changed points use disjoint sets of conic tangents. -/
structure Clean (R : Finset (PG F)) : Prop where
  arc : Arc R
  ext : ∀ p ∈ R,p ∉ conic F → (oddSecants (conic F) ∩ linePoints p).card = 2
  tangent : ∀ l ∈ oddSecants (conic F), multiplicity R l ≤ 1

theorem exact_delta (ht : (2:F) ≠ 0) (R : Finset (PG F)) :
    (R.card+2)*(Fintype.card F+1) ≤ (oddSecants (conic F ∆ R)).card +
      (conic F ∆ R).card + R.card*(R.card+2) ∧
    ((R.card+2)*(Fintype.card F+1) = (oddSecants (conic F ∆ R)).card +
      (conic F ∆ R).card + R.card*(R.card+2) ↔ Clean R) := by
  have t := delta_size (oddSecants (conic F)) (oddSecants R)
  rw [← linear,odd_conic_card ht] at t
  have s := delta_size (conic F) R
  rw [conic_size] at s
  have a := arcs R
  obtain ⟨b,be⟩ := flag_lower R (oddSecants (conic F))
  obtain ⟨c,ce⟩ := flag_upper ht R
  refine ⟨by nlinarith only [a,b,c,t,s],?_⟩
  constructor
  · intro e
    exact ⟨(arc_eq R).mp (by nlinarith only [e,a,b,c,t,s]),
      ce.mp (by nlinarith only [e,a,b,c,t,s]),be.mp (by nlinarith only [e,a,b,c,t,s])⟩
  rintro ⟨x,y,z⟩
  nlinarith only [(arc_eq R).mpr x,ce.mpr y,be.mpr z,t,s]

theorem by_distance (ht : (2:F) ≠ 0) (S : Finset (PG F)) :
    ((conic F ∆ S).card+2)*(Fintype.card F+1) ≤
      (oddSecants S).card + S.card + (conic F ∆ S).card*((conic F ∆ S).card+2) ∧
    (((conic F ∆ S).card+2)*(Fintype.card F+1) =
      (oddSecants S).card + S.card + (conic F ∆ S).card*((conic F ∆ S).card+2) ↔
      Clean (conic F ∆ S)) := by
  simpa only [symmDiff_symmDiff_cancel_left] using exact_delta ht (conic F ∆ S)

end Larger.Inverse

end OddSecants
