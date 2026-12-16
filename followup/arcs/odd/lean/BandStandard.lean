import BandMinimum
import StepUnified

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff

/-- The kth interval of exact values for symmetric differences of projective lines. -/
theorem intervals_projective {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {d j k : ℕ} (even : Even d) (hd : (2*k+3)^2 < d)
    (lo : 2*d*k < 2*j+k^2) (hi : 2*j+3*(k+1)^2+1 < 2*(k+1)*d)
    (hq : 136*(d+2)^2+1 ≤ Fintype.card F+30*(d+2))
    (h : Odd (Fintype.card F)) (dim : finrank F V = 3) :
    IsLeast {s : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = (d+1)*Fintype.card F+1-2*j ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = s}
      (Fintype.card F+1+d-2*(k+1+(j+k+1)%2)) := by
  exact projective_of_least dim (band_minimum (by rw [show 2*(k+1)+1=2*k+3 by omega];exact hd)
    lo hi hq h even)

end Larger.Inverse

end OddSecants
