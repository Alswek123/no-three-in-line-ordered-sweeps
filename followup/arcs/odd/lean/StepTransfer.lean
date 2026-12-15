import StepStandard
import StepEdge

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

theorem lines_of_least {r t : ℕ}
    (g : IsLeast {k : ℕ | ∃ S : Finset (PG F), S.card=r ∧ (oddSecants S).card=k} t) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (PG F)),
      (∀ L ∈ R, IsLine L) ∧ R.card = r ∧ (sumLines R).card = k}
      t := by
  constructor
  · obtain ⟨S,hs,he⟩ := g.1
    refine ⟨S.image linePoints,?_,?_,?_⟩
    · intro L hL
      obtain ⟨l,_,rfl⟩ := mem_image.mp hL
      exact is_line_iff.mpr ⟨l,rfl⟩
    · rw [card_image_of_injective _ equation_unique,hs]
    rw [duality,he]
  rintro k ⟨R,ok,size,rfl⟩
  obtain ⟨S,rfl,e⟩ := coordinates R ok
  rw [duality]
  exact g.2 ⟨S,e.trans size,rfl⟩
end Larger.Inverse

end OddSecants
