import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card

/-! Statement in terms of the integer determinant of three grid sites. -/
namespace Reveal

abbrev Site (n : ℕ) := Fin n × Fin n

def legalSet {n : ℕ} (T : Finset (Site n)) : Prop :=
  ∀ r ∈ T, ∀ x ∈ T, ∀ y ∈ T, r ≠ x → r ≠ y → x ≠ y →
    ((x.1.val:ℤ) - r.1.val) * ((y.2.val:ℤ) - r.2.val) ≠
    ((x.2.val:ℤ) - r.2.val) * ((y.1.val:ℤ) - r.1.val)

/-- Power saving for the number of legal sets between n and 2n points. -/
def countStatement : Prop :=
  ∀ n m : ℕ, 100000000 ≤ Real.log n → n ≤ m → m ≤ 2*n →
    ∀ A : Finset (Finset (Site n)), A.Nonempty →
      (∀ T ∈ A, T.card = m ∧ legalSet T) →
      Real.log (A.card : ℝ) ≤ ((m:ℝ) - (n:ℝ)/1000000) * Real.log n

end Reveal
