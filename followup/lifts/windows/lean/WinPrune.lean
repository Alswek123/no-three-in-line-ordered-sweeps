import WinPivot

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Keep almost all the mass and obtain a common bound on every linear readout.
No positivity assumption on the test is needed. The weights may be arbitrary reals. -/
open Matrix
variable {I Ω : Type*} [Fintype I] [DecidableEq I]

def Stable (v : Ω → I → ℤ) (p : Ω → ℝ) (K : ℝ) (T : Finset Ω) : Prop :=
  ∀ (b : I → ℝ) (w : Ω), w ∈ T →
    |readout b (v w)| ≤ K * ∑ u ∈ T, p u * |readout b (v u)|

variable {p : Ω → ℝ} {M Q K : ℝ} {v : Ω → I → ℤ}

omit [DecidableEq I] in
theorem discard_mass (hp : ∀ w, 0 ≤ p w) (hK : 0 < K)
    (T : Finset Ω) (b : I → ℝ) (w : Ω)
    (hw : K * ∑ u ∈ T, p u * |readout b (v u)| < |readout b (v w)|) :
    ∑ u ∈ T, p u ≤
      (∑ u ∈ T.filter (fun u =>
        2*(Fintype.card I : ℝ)*|readout b (v u)| ≤ |readout b (v w)|), p u) +
        2*(Fintype.card I : ℝ)/K := by
  let r : ℝ := 2*(Fintype.card I : ℝ)
  let g := fun t => |readout b (v t)|
  let P := fun u => r * g u ≤ g w
  have hr : 0 ≤ r := by unfold r; positivity
  have hg (u : Ω) : 0 ≤ g u := abs_nonneg _
  have hs : 0 ≤ ∑ u ∈ T, p u * g u := sum_nonneg fun i _ => mul_nonneg (hp i) (hg i)
  have hgw : 0 < g w := lt_of_le_of_lt (mul_nonneg hK.le hs) hw
  have hsum : (∑ u ∈ T.filter (fun u => ¬P u), p u) ≤ r / K := by
    apply le_of_mul_le_mul_right _ hgw
    calc
      _ ≤ r * ∑ u ∈ T.filter (fun u => ¬P u), p u * g u := by
        rw [sum_mul, mul_sum]
        apply sum_le_sum
        intro i hi
        have he : g w ≤ r*g i := (not_le.mp (mem_filter.mp hi).2).le
        rw [mul_left_comm r]
        exact mul_le_mul_of_nonneg_left he (hp i)
      _ ≤ r * ∑ u ∈ T, p u * g u := by
        apply mul_le_mul_of_nonneg_left _ hr
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
          mul_nonneg (hp i) (hg i)
      _ ≤ r / K * g w := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hK).mpr hw.le) hr
  calc
    _ = (∑ u ∈ T.filter P, p u) + (∑ u ∈ T.filter (fun u => ¬P u), p u) :=
      (sum_filter_add_sum_filter_not T P p).symm
    _ ≤ _ := add_le_add (le_refl _) hsum

omit [Fintype I] in
theorem allowed_insert {T U : Finset Ω} (hu : U ⊆ T) {f : I → Ω ⊕ I}
    (hf : allowed U f) {w : Ω} (hw : w ∈ T) (j : I) :
    allowed T (Function.update f j (.inl w)) := by
  intro i u he
  by_cases hh : i = j
  · subst i
    rw [Function.update_self] at he
    exact Sum.inl.inj he ▸ hw
  · rw [Function.update_of_ne hh] at he
    exact hu (hf i u he)

theorem prune_or [Nonempty I] (hp : ∀ w, 0 ≤ p w) (hK : 0 < K)
    (hq : 1 ≤ Q) (hv : ∀ f, 2 * volume v f ≤ Q) (k : ℕ) (T : Finset Ω) :
    (∃ S ⊆ T, Stable v p K S ∧
      ∑ w ∈ T, p w ≤ (∑ w ∈ S, p w) + k * (2*(Fintype.card I : ℝ)/K)) ∨
    (∃ f, allowed T f ∧ (2 : ℝ)^k ≤ score v Q f) := by
  induction k generalizing T with
  | zero =>
    right
    refine ⟨Sum.inr, ?_, by rw [pow_zero, score_start]⟩
    intro i w he
    cases he
  | succ k ih =>
    by_cases h : Stable v p K T
    · left
      exact ⟨T, fun _ x => x, h, le_add_of_nonneg_right (by positivity)⟩
    unfold Stable at h
    push_neg at h
    obtain ⟨b,w,hw,bad⟩ := h
    let U := T.filter (fun u =>
        2 * (Fintype.card I : ℝ) * |readout b (v u)| ≤ |readout b (v w)|)
    have hu : U ⊆ T := filter_subset _ _
    rcases ih U with ⟨S,hS,hs,hsum⟩ | ⟨f,hf,hscore⟩
    · left
      have loss : ∑ i ∈ T, p i ≤ (∑ i ∈ U, p i) + 2*(Fintype.card I : ℝ)/K :=
        discard_mass hp hK T b w bad
      refine ⟨S,hS.trans hu,hs,?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
    · right
      have hsc : 0 < score v Q f := lt_of_lt_of_le (by positivity) hscore
      have hwp : 0 < |readout b (v w)| :=
        lt_of_le_of_lt (mul_nonneg hK.le
          (sum_nonneg fun u _ => mul_nonneg (hp u) (abs_nonneg _))) bad
      obtain ⟨j,hj⟩ := pivot v f w b hq (hv f) hsc hwp
        (fun i u he => (mem_filter.mp (hf i u he)).2)
      refine ⟨_, allowed_insert hu hf hw j, ?_⟩
      rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left hscore (by norm_num)) hj

theorem prune [Nonempty I] (hp : ∀ w, 0 ≤ p w) (hK : 0 < K)
    (hm : 1 ≤ M) (hv : ∀ w i, |(v w i : ℝ)| ≤ M)
    (hq : 1 ≤ Q) (hQ : 2 * detBound (Fintype.card I) M ≤ Q)
    (k : ℕ) (hk : Q ^ Fintype.card I * detBound (Fintype.card I) M < 2^k)
    (T : Finset Ω) :
    ∃ S ⊆ T, Stable v p K S ∧
      ∑ w ∈ T, p w ≤ (∑ w ∈ S, p w) + k * (2*(Fintype.card I : ℝ)/K) := by
  have bound (f) : 2 * volume v f ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (bounded_volume v f hm hv) (by norm_num)) hQ
  rcases prune_or hp hK hq bound k T with h | ⟨f,_,hf⟩
  · exact h
  · exact (not_le_of_gt hk (le_trans hf (score_upper v hq hm hv f))).elim

end Bundles
end Reveal
