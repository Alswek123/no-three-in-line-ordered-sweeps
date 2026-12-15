import StepUnified
import StepExtremal

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff

theorem top_projective {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {d j : ℕ} (hd : 2 ≤ d) (even : Even d) (hj : j ≤ 2)
    (hq : 136*(d+2)^2+1 ≤ Fintype.card F+30*(d+2))
    (h : Odd (Fintype.card F)) (dim : finrank F V = 3) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = (d+1)*Fintype.card F+1-2*j ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = k}
      (Fintype.card F+1+d-2*j) := by
  exact projective_of_least dim (top hd even hj h hq)

end Larger.Inverse

end OddSecants
