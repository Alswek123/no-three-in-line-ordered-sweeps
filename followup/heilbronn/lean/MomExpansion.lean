import MomBase

/-!
A fixed power of a sum of products, with dependence allowed between any trials.
Only the joint moments of distinct representatives enter the hypotheses.
-/

namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {Ω J V G : Type*}
variable {E : (Ω → ℝ) → ℝ} {Z : Ω → ℝ}
variable {a : Atoms Ω J V} {U : Finset G} {group : G → Finset J}
variable {K d : ℕ} {valid : J → Prop}

structure Layout (a : Atoms Ω J V) (U : Finset G) (group : G → Finset J)
    (d : ℕ) (valid : J → Prop) : Prop where
  width : ∀ g ∈ U, (group g).card ≤ d
  distinct : ∀ g ∈ U, Set.InjOn a.site ↑(group g)
  allowed : ∀ g ∈ U, ∀ j ∈ group g, valid j

structure Ready (a : Atoms Ω J V) (valid : J → Prop) (s : Finset J) : Prop where
  distinct : Set.InjOn a.site ↑s
  allowed : ∀ j ∈ s, valid j

lemma empty_ready (a : Atoms Ω J V) (valid : J → Prop) : Ready a valid ∅ := by
  exact ⟨by simp, by simp⟩

variable [DecidableEq V] [DecidableEq J]

lemma Layout.extend (L : Layout a U group d valid) {s : Finset J} (hs : Ready a valid s)
    {g : G} (hg : g ∈ U) : Ready a valid (a.next s (group g)) := by
  refine ⟨a.next_site hs.distinct (L.distinct _ hg), ?_⟩
  intro j hj
  rcases mem_union.mp hj with h|h
  · exact hs.allowed j h
  · exact L.allowed _ hg j (mem_filter.mp h).1

omit [DecidableEq V] [DecidableEq J] in
lemma unfold_power (P : Positive E) (Z : Ω → ℝ)
    (a : Atoms Ω J V) (U : Finset G) (group : G → Finset J)
    (s : Finset J) (k : ℕ) :
    E (fun ω => Z ω * a.obsProd s ω * a.total U group ω ^ (k + 1)) =
    ∑ g ∈ U, E (fun ω =>
      Z ω * (a.obsProd s ω * a.obsProd (group g) ω) * a.total U group ω ^ k) := by
  rw [← P.sum U (fun g ω =>
      Z ω * (a.obsProd s ω * a.obsProd (group g) ω) * a.total U group ω ^ k)]
  congr 1
  funext ω
  rw [← sum_mul, ← mul_sum, ← mul_sum, pow_succ]
  unfold Atoms.total
  ring

lemma shift (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (a : Atoms Ω J V) (U : Finset G) (group : G → Finset J)
    (s t : Finset J) (k : ℕ) {R : ℝ}
    (h : E (fun ω => Z ω * a.obsProd (a.next s t) ω * a.total U group ω ^ k)
      ≤ a.massProd (a.next s t) * R) :
    E (fun ω => Z ω * (a.obsProd s ω * a.obsProd t ω) * a.total U group ω ^ k)
      ≤ a.massProd s * (a.price (s.image a.site) t * R) := by
  calc
    _ ≤ a.repeatCap s t * E (fun ω =>
          Z ω * a.obsProd (a.next s t) ω * a.total U group ω ^ k) := by
      rw [← P.scale]
      apply P.mono
      intro ω
      rw [← mul_assoc (a.repeatCap s t), mul_left_comm (a.repeatCap s t)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a.observation s t ω)
        (hZ ω)) (pow_nonneg (a.total_nonneg _ _ _) k)
    _ ≤ a.repeatCap s t * (a.massProd (a.next s t) * R) :=
      mul_le_mul_of_nonneg_left h (a.repeat_nonneg _ _)
    _ = _ := by rw [← mul_assoc, a.valuation, mul_assoc]

/-- Any deterministic upper potential on the representatives gives a moment bound.
The last observation at a previously used site is always replaced by its cap,
even if it has a different label from that site's first observation. -/
theorem expand (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (L : Layout a U group d valid) (F : ℕ → Finset J → ℝ)
    (leaves : ∀ s : Finset J, Ready a valid s → s.card ≤ K * d →
      E (fun ω => Z ω * a.obsProd s ω) ≤ a.massProd s * F 0 s)
    (step : ∀ k : ℕ, ∀ s : Finset J, Ready a valid s → s.card + (k+1) * d ≤ K * d →
      (∑ g ∈ U, a.price (s.image a.site) (group g) * F k (a.next s (group g))) ≤ F (k+1) s) :
    E (fun ω => Z ω * a.total U group ω ^ K) ≤ F K ∅ := by
  have main (k : ℕ) (s : Finset J) (hs : Ready a valid s) (hc : s.card + k * d ≤ K * d) :
      E (fun ω => Z ω * a.obsProd s ω * a.total U group ω ^ k) ≤ a.massProd s * F k s := by
    induction k generalizing s with
    | zero => simpa using leaves s hs (by simpa using hc)
    | succ k ih =>
      rw [unfold_power P]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (step k s hs hc) (a.mass_nonneg _))
      rw [mul_sum]
      apply sum_le_sum
      intro g hg
      apply shift P hZ
      apply ih _ (L.extend hs hg)
      have h := a.next_card s (group g)
      have b := L.width g hg
      rw [Nat.succ_mul] at hc
      omega
  simpa [Atoms.obsProd, Atoms.massProd] using main K ∅ (empty_ready a valid) (by simp)

end
end Heil.Mom
