import GridProblem
import Mathlib.Data.Fintype.Powerset

/-! Statement at saturation, without asymptotic notation or real exponents. -/
namespace Reveal

noncomputable def saturated (n : ℕ) : Finset (Finset (Site n)) := by
  classical
  exact Finset.univ.filter fun T => T.card = 2*n ∧ legalSet T

def saturatedStatement : Prop :=
  ∀ n : ℕ, 0 < n → (saturated n).card ^ 10000 ≤ n ^ (19999*n)

end Reveal
