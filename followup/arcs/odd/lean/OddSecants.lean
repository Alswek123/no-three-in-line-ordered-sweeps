import OddDual

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Balister, Bollobás, Füredi and Thompson, Conjecture 11.
Among all sets R of q+2 distinct lines of PG(2,F), q the odd
cardinality of F, the least size of their symmetric difference is
2q-2. Lines here are actual point sets of nonzero linear equations. -/
theorem BBFT11 (h : Odd (Fintype.card F)) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (PG F)),
      (∀ L ∈ R, IsLine L) ∧ R.card = Fintype.card F + 2 ∧ (sumLines R).card = k}
      (2*Fintype.card F-2) := by
  constructor
  · refine ⟨(exampleSet F).image linePoints,?_,?_,?_⟩
    · intro L hL
      obtain ⟨l,_,rfl⟩ := mem_image.mp hL
      exact is_line_iff.mpr ⟨l,rfl⟩
    · rw [card_image_of_injective _ equation_unique,example_size]
    rw [duality,example_exact h]
  rintro k ⟨R,ok,size,rfl⟩
  obtain ⟨S,rfl,e⟩ := coordinates R ok
  rw [duality]
  exact projective_lower h S (e.trans size)

end OddSecants
