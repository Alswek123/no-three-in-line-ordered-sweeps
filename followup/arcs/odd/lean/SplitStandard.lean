import SplitTarget
import SplitMixed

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
variable {D : Finset (PG F)}

theorem seven (hq : 8465 ≤ Fintype.card F) (h : Odd (Fintype.card F)) :
    IsLeast {k : ℕ | ∃ S : Finset (PG F), S.card=7*Fintype.card F-9 ∧
      (oddSecants S).card=k} (if (3:F)=0 then Fintype.card F+1 else Fintype.card F+5) := by
  by_cases ch : (3:F)=0
  · rw [if_pos ch]
    refine ⟨upper_three h ch,?_⟩
    rintro _ ⟨S,sz,rfl⟩
    exact (lower_seven hq h S sz).1
  rw [if_neg ch]
  refine ⟨other_case h (by omega),?_⟩
  rintro _ ⟨S,sz,rfl⟩
  exact Nat.le_of_not_lt (fun t => ch ((lower_seven hq h S sz).2 t))

/-- The minimum for 7q-9 distinct lines depends on the characteristic. -/
theorem seven_projective {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    (hq : 8465 ≤ Fintype.card F) (h : Odd (Fintype.card F)) (dim : finrank F V = 3) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = 7*Fintype.card F-9 ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = k}
      (if (3:F)=0 then Fintype.card F+1 else Fintype.card F+5) := by
  exact projective_of_least dim (seven hq h)

end Larger.Inverse

end OddSecants
