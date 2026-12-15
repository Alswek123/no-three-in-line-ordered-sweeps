import StepLower
import LargeStandard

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

theorem least_lines {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (even : Even d) (hb : b ≤ d) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (PG F)),
      (∀ L ∈ R, IsLine L) ∧ R.card = index d b (Fintype.card F) ∧ (sumLines R).card = k}
      (value d b (Fintype.card F)) := by
  constructor
  · obtain ⟨S,hs,he⟩ := (minimum hd hq h even hb).1
    refine ⟨S.image linePoints,?_,?_,?_⟩
    · intro L hL
      obtain ⟨l,_,rfl⟩ := mem_image.mp hL
      exact is_line_iff.mpr ⟨l,rfl⟩
    · rw [card_image_of_injective _ equation_unique,hs]
    rw [duality,he]
  rintro k ⟨R,ok,size,rfl⟩
  obtain ⟨S,rfl,e⟩ := coordinates R ok
  rw [duality]
  exact lower hd hq h even hb S (e.trans size)
end Larger.Inverse

end OddSecants
