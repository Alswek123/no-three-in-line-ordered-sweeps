import MomProcess

namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {n B H R K : ℕ} {d : Plan (Site n)}
variable {E : (d.End → ℝ) → ℝ}

def halt (d : Plan (Site n)) (z : d.End) : Prop :=
  ∃ v w, v ≠ w ∧ d.δ < z.val.cross d v w

def haltCost (n B H R K : ℕ) (m β δ : ℝ) :=
  (n:ℝ)^4 * (qConst K * (qBudget n B H R K R m β / (δ / 2))^K)

theorem stop_finite (P : Average d.Reach d.m zeroBook E)
    (hm : d.m * n ≤ 2) (hr : 0 < R)
    (off : ∀ v w i, d.off v w i → i ∉ line v w)
    (aim : ∀ z : d.End, ∀ i v, z.val.aim i v →
      height v i ≤ H ∨ ∃ r ∈ Risk.wit B R v i, z.val.hit r)
    (cap : ∀ z : d.End, ∀ u v, u ≠ v → z.val.joint u v ∅ ∅ ≤ 5)
    (K : ℕ) {W : d.End → ℝ}
    (hw : ∀ z, W z ≤ 1) (bad : ∀ z, 0 < W z → halt d z) :
    E W ≤ haltCost n B H R K d.m d.β d.δ := by
  let b := qBudget n B H R K R d.m d.β
  let event := fun j : Site n × Site n => fun z : d.End =>
    j.1 ≠ j.2 ∧ d.δ < z.val.cross d j.1 j.2
  have hδ : 0 < d.δ / 2 := by linarith [d.pos,d.start,d.fine]
  have each (j : Site n × Site n) (_ : j ∈ univ) :
      E (fun z => if event j z then 1 else 0) ≤ qConst K * (b / (d.δ / 2)) ^ K := by
    have hn : 1 ≤ n := Nat.zero_lt_of_lt j.1.1.isLt
    have hb : 0 ≤ b := qBudget_nonneg _ _ _ _ _ hn d.pos.le (d.pos.le.trans d.start)
    have hc : 0 ≤ qConst K := (Real.exp_pos _).le
    by_cases h : j.1 = j.2
    · simp only [event, h, ne_eq, not_true_eq_false, false_and, if_false, P.zero]
      positivity
    have mom := guard_moment P.toPositive (scan_trials d) hm
      (show d.m ≤ 1 by linarith [d.start,d.small]) hc B H h hr hr (scan_joint P cap)
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hδ _), mul_comm]
    have cut (z : d.End) (hz : (0:ℝ) < if event j z then 1 else 0) :
        d.δ / 2 ≤ dualAccount B H R j.1 j.2 wins pays z := by
      have he : event j z := by by_contra! hh; simp [hh] at hz
      linarith only [he.2,hδ,cross_account off aim z j.1 j.2]
    have h₀ := P.markov K (Z := fun _ => 1) (fun _ => zero_le_one)
      (fun z => account_pos (scan_trials d) _ _ _ _ _ z) hδ.le
      (fun z => show (if event j z then (1:ℝ) else 0) ≤ 1 by split <;> norm_num) cut
    exact h₀.trans (by simpa only [one_mul] using mom)
  have cover (z : d.End) (hz : 0 < W z) : ∃ i ∈ univ, event i z := by
    obtain ⟨v,w,hvw,g⟩ := bad z hz
    exact ⟨(v,w),mem_univ _,hvw,g⟩
  refine le_trans (P.toPositive.union (fun _ => zero_le_one) univ event
    (B := fun _ => qConst K * (b / (d.δ / 2)) ^ K) hw cover ?_) ?_
  · intro i hi
    refine le_trans ?_ (each i hi)
    apply P.mono
    intro z
    by_cases h : event i z <;> simp [h]
  rw [sum_const,nsmul_eq_mul,card_univ]
  simp only [Site, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, haltCost, b]
  exact le_of_eq (by ring)
end
end Heil.Mom
