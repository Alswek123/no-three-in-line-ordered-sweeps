import MomRisk

namespace Heil.Risk
open Finset Filter Mom
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

lemma loss_power {A b C t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (ht : 0 ≤ t) (hA : A ≤ 12/13*t) (hC : 4000000*C*b ≤ t) :
    Mom.estimate A b C 2 200 ≤ t ^ 200 * (1/10000) := by
  have u : (2:ℝ)*(12/13)^200 ≤ 1/20000 := by norm_num
  have e : 2 * A ^ 200 ≤ 1/20000 * t ^ 200 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hA 200)
      (show (0:ℝ) ≤ 2 by norm_num)).trans
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right u (pow_nonneg ht _)
  have f : (200:ℝ)*C*b*A^199 ≤ 1/20000*t^200 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha
      (show A ≤ t by linarith only [ht,hA]) 199) (show 0 ≤ (200:ℝ)*C*b by positivity)).trans
    rw [show t^200 = t * t^199 from pow_succ' t 199,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) (pow_nonneg ht _)
  unfold Mom.estimate
  rw [show (200:ℕ)-1=199 by rfl,Nat.cast_ofNat]
  linarith only [e,f]

variable {n B H : ℕ} {C : ℝ}

/-- A sufficient condition on the board size. -/
def ample (B H : ℕ) (C : ℝ) (n : ℕ) : Prop :=
  (∀ v : Site n, (1001 / (1000 * (n:ℝ)))^2 * ((badPairs B v).card : ℝ) ≤ 7/10 * Real.log n)
  ∧ 10000000*(C+1)*(allowance B H 200 + 1) ≤ Real.log n

theorem eventually_ample (B H : ℕ) (C : ℝ) : ∀ᶠ n : ℕ in atTop, ample B H C n := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (eventually_badPairs B).and (hlog.eventually (eventually_ge_atTop _))

theorem loss {Ω : Type*} {v : Site n} {U : Finset (Site n × Site n)}
    {X Y : Site n → Ω → ℝ} {m β : ℝ}
    {E : (Ω → ℝ) → ℝ} {Z W : Ω → ℝ}
    (sz : ample B H C n) (hC : 0 ≤ C) (hm : m = 1001/(1000*(n:ℝ)))
    (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (T : Trials X Y m β) (hβ : β ≤ 1)
    (hu : U ⊆ badPairs B v)
    (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ H < height p.1 p.2)
    (joint : ∀ s : Finset (Site n × Bool), Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s →
      (∀ j ∈ s, j.1 ≠ v) → s.card ≤ 200 * 2 →
      E (fun ω => Z ω * ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * C)
    (sharp : ∀ s : Finset (Site n × Bool), Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s →
      (∀ j ∈ s, j.1 ≠ v) → s.card ≤ 200 * 2 → separated (close H) v (s.image Prod.fst) →
      E (fun ω => Z ω * ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * 2)
    (hw : ∀ ω, W ω ≤ Z ω)
    (cut : ∀ ω, 0 < W ω → 78/100 * Real.log n ≤ ∑ p ∈ U, X p.1 ω * Y p.2 ω) :
    E W ≤ 1/10000 := by
  have np := Nat.zero_lt_of_lt v.1.isLt
  have hn : m*n ≤ 2 := by
    rw [hm,show 1001/(1000*(n:ℝ))*n = (1001/1000:ℝ) by field_simp; ring]
    norm_num
  have hb := allowance_nonneg B H 200
  have hprod := mul_nonneg hC hb
  have ht : 0 < 78/100 * Real.log n := by linarith only [hC,hb,hprod,sz.2]
  have hu' : (U.card:ℝ) * m ^ 2 ≤ 7/10 * Real.log n := by
    rw [mul_comm,hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu))
      (sq_nonneg _)).trans (sz.1 v)
  have h := risk_moment (K:=200) P hZ T hβ hn hC (by norm_num : (0:ℝ) ≤ 2) hu hh joint sharp
  apply le_of_mul_le_mul_left _ (pow_pos ht 200)
  apply (P.markov 200 hZ (fun ω => sum_nonneg fun _ _ =>
    mul_nonneg (T.x0 _ ω) (T.y0 _ ω)) ht.le hw cut).trans
  apply h.trans
  apply loss_power (by positivity) hb hC ht.le
  · linarith only [hu',hC,hb,hprod,sz.2]
  · linarith only [hC,hb,hprod,sz.2]

end
end Heil.Risk
