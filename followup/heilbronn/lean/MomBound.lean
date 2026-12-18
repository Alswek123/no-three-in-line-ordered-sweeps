import MomExpansion

namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {Ω J V G : Type*}
variable {E : (Ω → ℝ) → ℝ} {Z : Ω → ℝ}
variable {a : Atoms Ω J V} {U : Finset G} {group : G → Finset J}
variable {K d : ℕ} {valid : J → Prop}
variable {A b C D : ℝ} {Good : Finset J → Prop}
variable [DecidableEq V] [DecidableEq J]

omit [DecidableEq J] in
/-- The first, coarser estimate uses no exceptional groups. -/
theorem crude (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (L : Layout a U group d valid)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (joint : ∀ s : Finset J, Ready a valid s → s.card ≤ K * d →
      E (fun ω => Z ω * a.obsProd s ω) ≤ a.massProd s * C)
    (cost : ∀ S : Finset V, S.card ≤ K * d → (∑ g ∈ U, a.price S (group g)) ≤ A) :
    E (fun ω => Z ω * a.total U group ω ^ K) ≤ C * A ^ K := by
  apply expand P hZ L (fun k _ => C * A ^ k)
  · simpa using joint
  intro k s _ hc
  have h := cost (s.image a.site) (card_image_le.trans (by omega))
  rw [← sum_mul, pow_succ, ← mul_assoc C, mul_comm (C * A ^ k)]
  exact mul_le_mul_of_nonneg_right h (mul_nonneg hC (pow_nonneg hA k))

/-- If at most `b` of the per-step budget is exceptional, loss from the
first exception is at most `k * C * b * A ^ (k-1)`. -/
def estimate (A b C D : ℝ) (k : ℕ) : ℝ :=
  D * A ^ k + k * C * b * A ^ (k - 1)

def allowance (Good : Finset J → Prop) (A b C D : ℝ) (k : ℕ) (s : Finset J) :=
  if Good s then min (C * A ^ k) (estimate A b C D k) else C * A ^ k

omit [DecidableEq V] [DecidableEq J] in
lemma estimate_step (A b C D : ℝ) (k : ℕ) :
    A * estimate A b C D k + b * (C * A ^ k) = estimate A b C D (k + 1) := by
  cases k with
  | zero => simp [estimate]; ring
  | succ k =>
    simp only [estimate, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

omit [DecidableEq V] [DecidableEq J] in
lemma allowance_crude (Good : Finset J → Prop) (A b C D : ℝ) (k : ℕ) (s : Finset J) :
    allowance Good A b C D k s ≤ C * A ^ k := by
  unfold allowance
  split
  · exact min_le_left _ _
  · exact le_rfl

omit [DecidableEq V] [DecidableEq J] in
lemma allowance_good {s : Finset J} (hs : Good s) (A b C D : ℝ) (k : ℕ) :
    allowance Good A b C D k s ≤ estimate A b C D k := by
  rw [allowance, if_pos hs]
  exact min_le_right _ _

theorem refined (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (L : Layout a U group d valid)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (start : Good ∅)
    (joint : ∀ s : Finset J, Ready a valid s → s.card ≤ K * d →
      E (fun ω => Z ω * a.obsProd s ω) ≤ a.massProd s * C)
    (sharp : ∀ s : Finset J, Ready a valid s → s.card ≤ K * d → Good s →
      E (fun ω => Z ω * a.obsProd s ω) ≤ a.massProd s * D)
    (cost : ∀ S : Finset V, S.card ≤ K * d → (∑ g ∈ U, a.price S (group g)) ≤ A)
    (exceptional : ∀ s : Finset J, Ready a valid s → s.card ≤ K * d → Good s →
      (∑ g ∈ U with ¬Good (a.next s (group g)), a.price (s.image a.site) (group g)) ≤ b) :
    E (fun ω => Z ω * a.total U group ω ^ K) ≤ estimate A b C D K := by
  refine le_trans ?_ (allowance_good start A b C D K)
  apply expand P hZ L
  · intro s hs hc
    simp only [allowance, estimate, pow_zero, Nat.cast_zero, mul_one, zero_mul, add_zero]
    split
    · rename_i hg
      rcases le_total C D with h|h
      · rw [min_eq_left h]
        exact joint s hs hc
      · rw [min_eq_right h]
        exact sharp s hs hc hg
    · exact joint s hs hc
  intro k s hs hc
  have hcard : s.card ≤ K * d := by omega
  let S := s.image a.site
  have h := cost S (card_image_le.trans hcard)
  have hn := mul_nonneg hC (pow_nonneg hA k)
  have he : 0 ≤ estimate A b C D k := by unfold estimate; positivity
  have hcrude : (∑ g ∈ U, a.price S (group g) * allowance Good A b C D k
      (a.next s (group g))) ≤ C * A ^ (k + 1) := by
    calc
      _ ≤ ∑ g ∈ U, a.price S (group g) * (C * A ^ k) := sum_le_sum fun g _ =>
        mul_le_mul_of_nonneg_left (allowance_crude _ _ _ _ _ _ _) (a.price_nonneg _ _)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ, ← mul_assoc C, mul_comm (C * A ^ k)]
        exact mul_le_mul_of_nonneg_right h hn
  unfold allowance at *
  split
  · rename_i hg
    refine le_min hcrude ?_
    have hbad := exceptional s hs hcard hg
    calc
      _ ≤ ∑ g ∈ U, (a.price S (group g) * estimate A b C D k +
          (if ¬Good (a.next s (group g)) then a.price S (group g) else 0) * (C * A ^ k)) := by
        apply sum_le_sum
        intro g _
        by_cases hg' : Good (a.next s (group g))
        · simp only [hg', if_true, not_true_eq_false, if_false, zero_mul, add_zero]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (a.price_nonneg _ _)
        · rw [if_neg hg', if_pos hg']
          exact le_add_of_nonneg_left (mul_nonneg (a.price_nonneg _ _) he)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_filter, ← estimate_step]
        exact add_le_add (mul_le_mul_of_nonneg_right h he) (mul_le_mul_of_nonneg_right hbad hn)
  · exact hcrude

end
end Heil.Mom
