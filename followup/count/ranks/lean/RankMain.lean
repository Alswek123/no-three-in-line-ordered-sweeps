import RankSize
import RankBernstein

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! End-to-end finite inequalities. The choices may vary from one
revelation to the next. There is no asymptotic input in these statements.
Turning the finite expressions into the numerical asymptotic coefficients
of the paper is separate. -/
variable {V I : Type} [Fintype V] [DecidableEq V] {F : Family V}
  {L : Atlas V I}

def exact_cost (F : Family V) (c : ℝ) :=
  Real.log (F.sets.card : ℝ) + (∑ i ∈ range F.m, Real.log ((F.m-i : ℕ) : ℝ)) +
    F.m*Real.log c

def energy (P : Choice L F) (j : ℕ) := F.expect j (Z P.M F)

/-- The entropy budget for a finite uniform family and an arbitrary
sequence of rank menus on an arbitrary family of lines. -/
theorem finite_count (P : ℕ → Choice L F) (hl : L.legal F)
    {c : ℝ} (hc : 0 < c) {b : ℝ} (hb : 0 ≤ b) :
    exact_cost F c ≤
      ∑ j ∈ range F.m, (first F c j+b*
        (energy (P j) j-energy (P j) (j+1)-reward (P j) j)) := by
  apply le_trans (begin_count F hc)
  apply sum_le_sum
  intro j hj
  exact le_add_of_nonneg_right (mul_nonneg hb
    (sub_nonneg.mpr (step_reward (P j) hl j (mem_range.mp hj))))

/-- A useful version when the initial and updated scores are
bounded in terms of the rank control function. C is any additive
cost of using the current menu, common to the two laws. -/
theorem controlled_count (P : ℕ → Choice L F) (hl : L.legal F)
    {c : ℝ} (hc : 0 < c) {b : ℝ} (hb : 0 ≤ b)
    (W C E : ℕ → ℝ)
    (later : ∀ j, j < F.m → W (j+1) ≤ C j + b*energy (P j) (j+1))
    (time : ∀ j, j < F.m →
      first F c j ≤ b*reward (P j) j -
        (C j + b*energy (P j) j-W j) + E j) :
    exact_cost F c ≤ W 0-W F.m+∑ j ∈ range F.m, E j := by
  have loss : ∀ j, j < F.m → b*reward (P j) j ≤
      (C j + b*energy (P j) j)-W (j+1)+0 := by
    intro j hj
    have h := mul_le_mul_of_nonneg_left (step_reward (P j) hl j hj) hb
    change b*reward (P j) j ≤ b*(energy (P j) j - energy (P j) (j+1)) at h
    linarith only [h,later j hj]
  have u := flow (first F c) (fun j => b*reward (P j) j) E (fun _ => 0)
    (fun j => C j+b*energy (P j) j) W time loss
  simp only [zero_add] at u
  exact (begin_count F hc).trans u

end Ranked
end Reveal
