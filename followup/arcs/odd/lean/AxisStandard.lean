import AxisCriterion
import BandStandard

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff

/-- Every even argument in the indicated block. The only arithmetic test is a question
about distinct even residues in a sumset modulo the order of the multiplicative group. -/
theorem blocks_projective {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {d j k : ℕ} (even : Even d) (hd : (2*k+3)^2 < d)
    (lo : 2*d*k ≤ 2*j+3*k^2+1) (hi : 2*j+3*(k+1)^2+1 < 2*(k+1)*d)
    (hq : 136*(d+2)^2+1 ≤ Fintype.card F+30*(d+2))
    (h : Odd (Fintype.card F)) (dim : finrank F V = 3) :
    IsLeast {s : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = (d+1)*Fintype.card F+1-2*j ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = s}
      (Fintype.card F+1+d-2*(if j%2=k%2 ∧
        ∃ D : Finset (ZMod (Fintype.card F-1)), D.card=k ∧
        2*d*k+4+4*((image₂ (· + ·) D D).filter Even).card ≤ 2*j+3*k^2+k%2+2*k
          then k+2 else k+(j+k)%2)) := by
  have z := projective_of_least dim (full_minimum hd even lo hi h hq)
  simpa only [chosen,axis_as_sums h,fallback,evenSums] using z

end Larger.Inverse

end OddSecants
