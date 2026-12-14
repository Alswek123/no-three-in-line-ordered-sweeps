import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Statement file. It has no imports from the proof.
See Prellberg, arXiv:2605.09215v2, pp. 5 and 9.
The weight function is only used on the indicated colour class. -/

open Filter Topology
namespace Prellberg
noncomputable section

def cells (n : ℕ) (e : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Ico 0 (n:ℤ)) ×ˢ (Finset.Ico 0 (n:ℤ))).filter
    (fun p => (p.1+p.2)%2 = e)

def feasible (n : ℕ) (e : ℤ) (w : ℤ × ℤ → ℝ) : Prop :=
  (∀ p ∈ cells n e, 0 ≤ w p) ∧
  (∀ i : ℤ, (∑ p ∈ cells n e, if p.1 = i then w p else 0) ≤ 2) ∧
  (∀ j : ℤ, (∑ p ∈ cells n e, if p.2 = j then w p else 0) ≤ 2) ∧
  (∀ k : ℤ, (∑ p ∈ cells n e, if p.1+p.2 = k then w p else 0) ≤ 2) ∧
  (∀ l : ℤ, (∑ p ∈ cells n e, if p.1-p.2 = l then w p else 0) ≤ 2)

def attainable (n : ℕ) (e : ℤ) : Set ℝ :=
  {x | ∃ w : ℤ × ℤ → ℝ, feasible n e w ∧ (∑ p ∈ cells n e, w p) = x}

def Lmono (n : ℕ) (e : ℤ) := sSup (attainable n e)

def polynomial (x : ℝ) := 401*x^3 - 1744*x^2 + 2240*x - 768

def middleRoot (z : ℝ) : Prop :=
  polynomial z = 0 ∧ ∃ a b : ℝ, a < z ∧ z < b ∧
    ∀ t : ℝ, polynomial t = 0 ↔ t=a ∨ t=z ∨ t=b

def conjectureOne : Prop :=
  ∃ z : ℝ, middleRoot z ∧
    Tendsto (fun m : ℕ => Lmono (2*m+1) 0 / ((2*m+1:ℕ):ℝ)) atTop (𝓝 z) ∧
    Tendsto (fun m : ℕ => Lmono (2*m+1) 1 / ((2*m+1:ℕ):ℝ)) atTop (𝓝 z) ∧
    ∀ e : ℤ, (e=0 ∨ e=1) →
      Tendsto (fun m : ℕ => Lmono (2*m) e / ((2*m:ℕ):ℝ)) atTop (𝓝 z)

end
end Prellberg
