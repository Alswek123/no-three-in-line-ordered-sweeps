import SameMinimum
import MaxPowers
import Lattice

/-!
Quantitative upper and lower estimates for the minimum size of an
inclusion-maximal no-three-in-line set in the ordinary integer square.
No slope or parity restriction is imposed. All logarithms are natural.
-/
namespace GardnerBounds

open Real Filter Asymptotics

/-- The common minimum lies between the two stated functions for every
sufficiently large side length. -/
theorem both_bounds :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (n:ℝ)^((4:ℝ)/5) * exp (-C * (log n / log (log n))) ≤ (MCap.minimum n : ℝ) ∧
      (MCap.minimum n : ℝ) ≤ n * exp (-(1/2000:ℝ) * (log n / log (log n))) := by
  obtain ⟨C, hC, L, low⟩ := Fifths.gardner
  obtain ⟨U, high⟩ := eventually_atTop.1 MCap.minimum_rate
  refine ⟨C, hC, max L U, fun n hn => ⟨?_, ?_⟩⟩
  · rw [same_minimum]
    exact low n (le_of_max_le_left hn)
  · exact high n (le_of_max_le_right hn)

/-- The little-o statement for the definition used by the lower bound. -/
theorem log_powers (A : ℝ) :
    (fun n : ℕ => (Fifths.minMax n : ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ) / (log n)^A) := by
  simpa only [same_minimum] using MCap.minimum_log_power A

end GardnerBounds
