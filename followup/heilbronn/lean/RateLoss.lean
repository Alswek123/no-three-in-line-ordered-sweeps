import RateDegree
import MomRisk
import RiskException

namespace Heil.Rate
open Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {Ω : Type*} {n B H K : ℕ} {v : Site n} {U : Finset (Site n × Site n)}
variable {X Y : Site n → Ω → ℝ} {m β C D : ℝ}
variable {E : (Ω → ℝ) → ℝ} {Z : Ω → ℝ}

theorem risk_moment (hd : degree U) (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (T : Trials X Y m β) (hβ : β ≤ 1) (hn : m * n ≤ 2) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : U ⊆ badPairs B v)
    (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ H < height p.1 p.2)
    (joint : ∀ s : Finset (Site n × Bool), Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s → (∀ j ∈ s, j.1 ≠ v) →
      s.card ≤ K * 2 → E (fun ω => Z ω * ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * C)
    (sharp : ∀ s : Finset (Site n × Bool), Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s → (∀ j ∈ s, j.1 ≠ v) →
      s.card ≤ K * 2 → separated (Risk.close H) v (s.image Prod.fst) →
      E (fun ω => Z ω * ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * D)
    : E (fun ω => Z ω * (∑ p ∈ U, X p.1 ω * Y p.2 ω) ^ K) ≤
      estimate (U.card * m ^ 2 + Risk.allowance 2 H K) (Risk.allowance 2 H K) C D K := by
  refine pair_moment P hZ T hβ (Risk.allowance_nonneg _ _ _) hC hD ?_ ?_ ?_ joint sharp
    (Heil.Rate.exceptional hd K T.hm hn hu hh)
  · intro i
    simp [Risk.close, height, dist, gap]
  · intro i j h
    rw [Risk.close, geo_height_comm]
    exact h
  · rintro ⟨i,j⟩ h
    exact Risk.distinct (hu h)

end
end Heil.Rate




namespace Heil.Rate
open Risk
open Finset Filter Mom
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

lemma loss_power {A b C t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (ht : 0 ≤ t) (hA : A ≤ 249/250*t) (hC : 60000000*C*b ≤ t) :
    Mom.estimate A b C 2 3000 ≤ t ^ 3000 * (1/10000) := by
  have u : (2:ℝ)*(249/250)^3000 ≤ 1/20000 := by
    have small : (249/250:ℝ)^100 ≤ 67/100 := by norm_num
    rw [show (3000:ℕ) = 100*30 by rfl,pow_mul]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 30)
      (by norm_num : (0:ℝ) ≤ 2)).trans
    norm_num
  have e : 2 * A ^ 3000 ≤ 1/20000 * t ^ 3000 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hA 3000)
      (show (0:ℝ) ≤ 2 by norm_num)).trans
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right u (pow_nonneg ht _)
  have f : (3000:ℝ)*C*b*A^2999 ≤ 1/20000*t^3000 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha
      (show A ≤ t by linarith only [ht,hA]) 2999) (show 0 ≤ (3000:ℝ)*C*b by positivity)).trans
    rw [show t^3000 = t * t^2999 from pow_succ' t 2999,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) (pow_nonneg ht _)
  unfold Mom.estimate
  rw [show (3000:ℕ)-1=2999 by rfl,Nat.cast_ofNat]
  linarith only [e,f]

variable {n B H : ℕ} {C : ℝ}

theorem loss {Ω : Type*} {v : Site n} {U : Finset (Site n × Site n)}
    {X Y : Site n → Ω → ℝ} {m β : ℝ}
    {E : (Ω → ℝ) → ℝ} {Z W : Ω → ℝ}
    (hd : degree U) (sz : (∀ v : Site n, (1001 / (1000 * (n:ℝ)))^2 *
      ((badPairs B v).card : ℝ) ≤ 9875/10000 * Real.log n)
      ∧ 100000000*(C+1)*(allowance 2 H 3000 + 1) ≤ Real.log n) (hC : 0 ≤ C) (hm : m = 1001/(1000*(n:ℝ)))
    (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (T : Trials X Y m β) (hβ : β ≤ 1)
    (hu : U ⊆ badPairs B v)
    (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ H < height p.1 p.2)
    (joint : ∀ s : Finset (Site n × Bool), Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s →
      (∀ j ∈ s, j.1 ≠ v) → s.card ≤ 3000 * 2 →
      E (fun ω => Z ω * ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * C)
    (sharp : ∀ s : Finset (Site n × Bool), Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s →
      (∀ j ∈ s, j.1 ≠ v) → s.card ≤ 3000 * 2 → separated (close H) v (s.image Prod.fst) →
      E (fun ω => Z ω * ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * 2)
    (hw : ∀ ω, W ω ≤ Z ω)
    (cut : ∀ ω, 0 < W ω → 992/1000 * Real.log n ≤ ∑ p ∈ U, X p.1 ω * Y p.2 ω) :
    E W ≤ 1/10000 := by
  have np := Nat.zero_lt_of_lt v.1.isLt
  have hn : m*n ≤ 2 := by
    rw [hm,show 1001/(1000*(n:ℝ))*n = (1001/1000:ℝ) by field_simp; ring]
    norm_num
  have hb := allowance_nonneg 2 H 3000
  have hprod := mul_nonneg hC hb
  have ht : 0 < 992/1000 * Real.log n := by linarith only [hC,hb,hprod,sz.2]
  have hu' : (U.card:ℝ) * m ^ 2 ≤ 9875/10000 * Real.log n := by
    rw [mul_comm,hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu))
      (sq_nonneg _)).trans (sz.1 v)
  have h := Heil.Rate.risk_moment (K:=3000) hd P hZ T hβ hn hC (by norm_num : (0:ℝ) ≤ 2) hu hh joint sharp
  apply le_of_mul_le_mul_left _ (pow_pos ht 3000)
  apply (P.markov 3000 hZ (fun ω => sum_nonneg fun _ _ =>
    mul_nonneg (T.x0 _ ω) (T.y0 _ ω)) ht.le hw cut).trans
  apply h.trans
  apply loss_power (by positivity) hb hC ht.le
  · linarith only [hu',hC,hb,hprod,sz.2]
  · linarith only [hC,hb,hprod,sz.2]

end
end Heil.Rate


