import GridProblem
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

/-- A permutation plot contains a no-three-in-line set of size at least m. -/
def survives {n : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ T : Finset (Site n), m ≤ T.card ∧ legalSet T ∧ ∀ x ∈ T, σ x.1 = x.2

open scoped Classical in
def winners (n m : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (survives m)

/-- A finite tail inequality for a uniformly chosen permutation of n labels. -/
def permutationStatement : Prop :=
  ∀ n m : ℕ, 30000 ≤ Real.log n → 6 ≤ m → m ≤ n →
    1000000 * (n:ℝ)^2 * Real.log (Real.log n) ≤ (m:ℝ)^2 * Real.log n →
    ((winners n m).card:ℝ) / n.factorial ≤
      Real.exp (-((m:ℝ)^3 * Real.log n / (120000 * (n:ℝ)^2)))

/-- The i-th row has r possible responses in each slot. The two
responses in a row use the same random symbol. -/
def seen {n r : ℕ} (g h : Fin n → Fin r → Fin n) (f : Fin n → Fin r)
    (x : Site n) : Prop :=
  g x.1 (f x.1) = x.2 ∨ h x.1 (f x.1) = x.2

open scoped Classical in
def shifts {n r : ℕ} (g h : Fin n → Fin r → Fin n) (k : ℕ) :
    Finset (Fin n → Fin r) :=
  univ.filter fun f =>
    ∃ T : Finset (Site n), k ≤ T.card ∧ legalSet T ∧ ∀ x ∈ T, seen g h f x

/-- The chance to keep 2m points after independent row choices.
Within a row the two slots may be arbitrarily dependent. -/
def rowStatement : Prop :=
  ∀ n r m : ℕ, 30000 ≤ Real.log r → 6 ≤ m → m ≤ n →
    1000000 * (n:ℝ)^2 * Real.log (Real.log r) ≤ (m:ℝ)^2 * Real.log r →
    ∀ g h : Fin n → Fin r → Fin n,
      (∀ i, Function.Injective (g i)) → (∀ i, Function.Injective (h i)) →
      ((shifts g h (2*m)).card:ℝ) / (r:ℝ)^n ≤
        2 * Real.exp (-((m:ℝ)^3 * Real.log r / (120000 * (n:ℝ)^2)))

end Shuffle
end Reveal
