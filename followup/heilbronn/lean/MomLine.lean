import MomBound

/-! The tilted line guard requires joint moments only for *sets* of at
most K distinct sites on the line. No independence hypothesis is used. -/

namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {Ω V I : Type*} {E : (Ω → ℝ) → ℝ} {Z : Ω → ℝ}
variable {K : ℕ} {m β C : ℝ} {L : Finset V} {Y : V → Ω → ℝ}

lemma overlap_cost (S L : Finset V) [DecidableEq V]
    (hs : S.card ≤ K) (hm : 0 ≤ m) (hb : 0 ≤ β) :
    (∑ i ∈ L, if i ∈ S then β else m) ≤ L.card * m + K * β := by
  rw [sum_ite, add_comm, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hm
  · have hsub : (L.filter fun i => i ∈ S) ⊆ S := fun _ h => (mem_filter.mp h).2
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hsub).trans hs)) hb

theorem line_moment (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (hm : 0 ≤ m) (hb : 0 ≤ β) (hC : 0 ≤ C)
    (hy : ∀ i ω, 0 ≤ Y i ω) (hy' : ∀ i ω, Y i ω ≤ β)
    (joint : ∀ s : Finset V, s ⊆ L → s.card ≤ K →
      E (fun ω => Z ω * ∏ i ∈ s, Y i ω) ≤ m ^ s.card * C) :
    E (fun ω => Z ω * (∑ i ∈ L, Y i ω) ^ K) ≤ C * (L.card * m + K * β) ^ K := by
  let a : Atoms Ω V V := ⟨id, Y, fun _ => β, fun _ => m, hy, hy', fun _ => hb, fun _ => hm⟩
  let group : V → Finset V := fun i => {i}
  have hL : Layout a L group 1 (fun i => i ∈ L) := by
    refine ⟨by simp [group], ?_, ?_⟩
    · intro g _
      exact Function.injective_id.injOn
    · intro g hg j hj
      rwa [show j = g from mem_singleton.mp hj]
  have hj (s : Finset V) (hs : Ready a (fun i => i ∈ L) s) (hc : s.card ≤ K * 1) :
      E (fun ω => Z ω * a.obsProd s ω) ≤ a.massProd s * C := by
    simpa only [Atoms.obsProd, Atoms.massProd, a, prod_const] using
      joint s (fun j h => hs.allowed j h) (by simpa using hc)
  have hw (S : Finset V) (hc : S.card ≤ K * 1) :
      (∑ g ∈ L, a.price S (group g)) ≤ L.card * m + K * β := by
    simpa only [Atoms.price, group, prod_singleton, a, id_eq] using
      overlap_cost S L (K := K) (by simpa using hc) hm hb
  simpa only [Atoms.total, Atoms.obsProd, group, prod_singleton, a] using
    crude P hZ hL (by positivity : 0 ≤ L.card * m + K * β) hC hj hw

theorem line_retirement (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (hm : 0 ≤ m) (hb : 0 ≤ β) (hC : 0 ≤ C)
    (hy : ∀ i ω, 0 ≤ Y i ω) (hy' : ∀ i ω, Y i ω ≤ β)
    (joint : ∀ s : Finset V, s ⊆ L → s.card ≤ K →
      E (fun ω => Z ω * ∏ i ∈ s, Y i ω) ≤ m ^ s.card * C)
    {W : Ω → ℝ} {θ : ℝ} (ht : 0 < θ)
    (hw : ∀ ω, W ω ≤ Z ω) (cut : ∀ ω, 0 < W ω → θ ≤ ∑ i ∈ L, Y i ω) :
    E W ≤ C * ((L.card * m + K * β) / θ) ^ K := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ht _), mul_comm]
  exact (P.markov K hZ (fun _ => sum_nonneg (fun _ _ => hy _ _)) ht.le hw cut).trans
    (line_moment P hZ hm hb hC hy hy' joint)

lemma Positive.union (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (T : Finset I) (bad : I → Ω → Prop) {W : Ω → ℝ} {B : I → ℝ}
    (hw : ∀ ω, W ω ≤ Z ω) (cover : ∀ ω, 0 < W ω → ∃ i ∈ T, bad i ω)
    (each : ∀ i ∈ T, E (fun ω => if bad i ω then Z ω else 0) ≤ B i) :
    E W ≤ ∑ i ∈ T, B i := by
  refine le_trans ?_ (sum_le_sum each)
  rw [← P.sum T (fun i ω => if bad i ω then Z ω else 0)]
  apply P.mono
  intro ω
  have hn (i : I) (_ : i ∈ T) : 0 ≤ if bad i ω then Z ω else 0 := by
    split
    · exact hZ _
    · exact le_rfl
  by_cases hp : 0 < W ω
  · obtain ⟨i, hi, hb⟩ := cover ω hp
    exact le_trans (by simpa only [if_pos hb] using hw ω) (single_le_sum hn hi)
  · exact le_trans (le_of_not_gt hp) (sum_nonneg hn)

end
end Heil.Mom
