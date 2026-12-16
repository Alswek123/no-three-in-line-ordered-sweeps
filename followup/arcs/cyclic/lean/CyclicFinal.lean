import CyclicPositive
import CyclicNineTen
import CyclicFourRows
import CyclicFive
import CyclicSixteen
import CyclicSeven
import CyclicTwentyFour

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

/-- Eight finite exclusions, all verified in the kernel. -/
theorem core_free : CoreFree := by
  intro n c
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no9
  · exact no10
  · exact no14
  · exact Cross.FiveRows.no15
  · exact Slice.no16
  · exact Cross.no21
  · exact no24
  · exact no33

/-- A permutation with no zero-determinant triple exists exactly at
1, 2, 4, 6, 8 and 12. No restriction on the factorization of n. -/
theorem classification : Classification := classification_of_core core_free

/-- If bijectivity is dropped, the additional possibilities are primes. -/
theorem graphs (n : ℕ) (pos : 0 < n) :
    ExistsGraph n ↔ n.Prime ∨ Exceptions n := by
  constructor
  · intro g
    exact or_iff_not_imp_left.mpr (reduce_graph pos core_free g)
  rintro (p|e)
  · exact prime_graph p
  obtain ⟨_,h⟩ := exception_has e
  exact ⟨_,h⟩

#print axioms CyclicTriples.core_free
#print axioms CyclicTriples.classification
#print axioms CyclicTriples.graphs

end CyclicTriples
