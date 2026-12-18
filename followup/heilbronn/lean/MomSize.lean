import MomScale

namespace Heil.Mom
open Filter
noncomputable section
set_option maxHeartbeats 2500000
variable {n B H R K : ℕ} {x m β δ : ℝ}

def qCoeff (B H K : ℕ) :=
  (K*3:ℝ) * (Risk.vCap B H K ^ 2 + Risk.vCap B H K) +
    2 * (dualCoeff B H K + commonCoeff B * 2)

theorem Scale.qbound (s : Scale n R x β) (hm : 0 ≤ m) (hn : m*n ≤ 2) (B H K : ℕ) :
    qBudget n B H R K R m β * x ^ 3 ≤ qCoeff B H K := by
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one s.lo
  have hg : 0 ≤ commonCoeff B := by unfold commonCoeff; positivity
  have hd : 0 ≤ dualCoeff B H K := by unfold dualCoeff; positivity
  have ht : 0 ≤ dualCoeff B H K + commonCoeff B * (m*n) := by positivity
  calc
    _ ≤ ((K*3:ℝ)*β*(Risk.vCap B H K ^ 2 + Risk.vCap B H K) +
          m*(dualCoeff B H K * x^27 + commonCoeff B * x^57 * m)) * x^3 := by
      unfold qBudget guardBudget
      gcongr
      · exact s.dual B H K
      · exact s.common B
    _ = (K*3:ℝ)*(β*x^3)*(Risk.vCap B H K ^ 2 + Risk.vCap B H K) +
          (m*n)*(dualCoeff B H K + commonCoeff B * (m*n)) := by rw [← s.eq]; ring
    _ ≤ _ := by
      rw [s.bound, mul_one]
      unfold qCoeff
      exact add_le_add le_rfl (mul_le_mul hn
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn hg)) ht (by norm_num))

def required (B H : ℕ) (δ : ℝ) :=
  10000 * qConst 60 * (qCoeff B H 60 / (δ / 2)) ^ 60

lemma Scale.turn (s : Scale n R x β) (hm : 0 ≤ m) (hb : 0 ≤ β) (hn : m*n ≤ 2)
    (hd : 0 < δ) (B H : ℕ) :
    haltCost n B H R 60 m β δ * (10000 * n) * n ≤ required B H δ := by
  have hn1 : (1:ℝ) ≤ n := by rw [← s.eq]; exact one_le_pow₀ s.lo
  have hn' : 1 ≤ n := by exact_mod_cast hn1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one s.lo
  have hq := qBudget_nonneg B H R 60 R hn' hm hb
  have hc : 0 ≤ qConst 60 := (Real.exp_pos _).le
  let b := qBudget n B H R 60 R m β
  have e : haltCost n B H R 60 m β δ * (10000 * n) * n =
      10000 * qConst 60 * (b * x ^ 3 / (δ / 2)) ^ 60 := by
    change (n:ℝ)^4 * (qConst 60 * (b / (δ / 2))^60) * (10000 * n) * n = _
    rw [← s.eq]
    ring
  rw [e, required]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀
  · unfold b
    positivity
  · exact div_le_div_of_nonneg_right (s.qbound hm hn B H 60) (by positivity)

lemma Scale.loss (s : Scale n R x β) (hm : 0 ≤ m) (hb : 0 ≤ β) (hn : m*n ≤ 2)
    (hd : 0 < δ) (hsize : required B H δ ≤ n) :
    haltCost n B H R 60 m β δ ≤ 1 / (10000 * n) := by
  have hn1 : (1:ℝ) ≤ n := by rw [← s.eq]; exact one_le_pow₀ s.lo
  have hn' : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right
    ((s.turn hm hb hn hd B H).trans (hsize.trans (one_mul _).symm.le)) hn'

theorem eventually_required (B H : ℕ) (δ : ℝ) :
    ∀ᶠ n : ℕ in atTop, required B H δ ≤ n :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

end
end Heil.Mom
