import GridProblem
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-! Size-specific counts and the negative logarithm of the legal fraction.
The theorems require positivity separately since Real.log 0 is totalized. -/
namespace Reveal

noncomputable def inside {n : ℕ} (U : Finset (Site n)) (m : ℕ) : Finset (Finset (Site n)) := by
  classical
  exact U.powerset.filter fun T => T.card = m ∧ legalSet T

noncomputable def costOn {n : ℕ} (U : Finset (Site n)) (m : ℕ) : ℝ :=
  Real.log (U.card.choose m : ℝ) - Real.log ((inside U m).card : ℝ)

noncomputable def boards (n m : ℕ) := inside (Finset.univ : Finset (Site n)) m

noncomputable def logCost (n m : ℕ) : ℝ :=
  Real.log ((n^2).choose m : ℝ) - Real.log ((boards n m).card : ℝ)

def colour (n e : ℕ) : Finset (Site n) :=
  Finset.univ.filter fun x => (x.1.val + x.2.val)%2 = e

def sparseStatement : Prop :=
  ∀ n m : ℕ, 30000 ≤ Real.log n → 3 ≤ m →
    4096*(m:ℝ)^2*(1+Real.log n) ≤ (n:ℝ)^2 →
    (boards n m).Nonempty ∧
      (m:ℝ)*(m-1)*(m-2)*Real.log n ≤ 30000*(n:ℝ)^2*logCost n m ∧
      (n:ℝ)^2*logCost n m ≤ 3000*(m:ℝ)*(m-1)*(m-2)*Real.log n

def denseConclusion {n : ℕ} (U : Finset (Site n)) (m : ℕ) : Prop :=
  (inside U m).Nonempty ∧
    (m:ℝ)*(m-1)*(m-2)*Real.log n ≤ 30000*(n:ℝ)^2*costOn U m ∧
    (n:ℝ)^2*costOn U m ≤ 180000*(m:ℝ)*(m-1)*(m-2)*Real.log n

def denseStatement : Prop :=
  ∀ n m : ℕ, 120000 ≤ Real.log n → 3 ≤ m →
    262144*(m:ℝ)^2*(1+Real.log n) ≤ (n:ℝ)^2 →
    ∀ U : Finset (Site n), n^2 ≤ 4*U.card → denseConclusion U m

def colourStatement : Prop :=
  ∀ n m e : ℕ, e < 2 → 120000 ≤ Real.log n → 3 ≤ m →
    262144*(m:ℝ)^2*(1+Real.log n) ≤ (n:ℝ)^2 →
    denseConclusion (colour n e) m
end Reveal
