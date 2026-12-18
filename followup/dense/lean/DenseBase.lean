import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Dense
open Finset
noncomputable section

def xs (P q : ℕ) := (range P).filter fun x => q+1 ≤ q*x%P ∧ q*x%P ≤ (P-1)/2

def pt (P q x t : ℕ) : ℕ × ℕ := (P*x+q*t, P*(x^2%P)+t^2)

def pts (P q : ℕ) : Finset (ℕ × ℕ) :=
  (xs P q ×ˢ Icc 1 q).image fun i => pt P q i.1 i.2

def det (a b c : ℕ × ℕ) : ℤ :=
  ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) - ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1)

def Cap (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0

def InBoard (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop := ∀ a ∈ S, a.1 < n ∧ a.2 < n

/-- Height of the primitive secant direction, extended by zero on the diagonal. -/
def height (a b : ℕ × ℕ) : ℕ :=
  max (Nat.dist a.1 b.1) (Nat.dist a.2 b.2) /
    Nat.gcd (Nat.dist a.1 b.1) (Nat.dist a.2 b.2)

def weight (a b : ℕ × ℕ) : ℝ := (height a b : ℝ)⁻¹

/-- Each unordered pair contributes once. -/
def energy (S : Finset (ℕ × ℕ)) : ℝ := (∑ a ∈ S, ∑ b ∈ S, weight a b) / 2

def R (q : ℕ) : ℝ := (∑ s ∈ Icc 1 q, (Nat.gcd q s : ℝ)) / q

end
end Dense
