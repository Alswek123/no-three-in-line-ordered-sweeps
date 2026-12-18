import Records
import GeoBucket
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Heil.Risk
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {n H : ℕ} {d : Plan (Site n)} {z : Book (Site n)} {v : Site n}
variable {U : Finset (Site n × Site n)}

lemma pair_sum (z : Book (Site n)) (U : Finset (Site n × Site n)) :
    (∑ i : Site n, ∑ r : Site n, if (r,i) ∈ U then z.X r * z.pay i else 0) =
      ∑ p ∈ U, z.X p.1 * z.pay p.2 := by
  rw [sum_comm]
  have h : ((univ : Finset (Site n)) ×ˢ (univ : Finset (Site n))).filter
      (fun p => p ∈ U) = U := by ext p; simp
  have e := sum_product (univ : Finset (Site n)) (univ : Finset (Site n))
    (fun p => if p ∈ U then z.X p.1 * z.pay p.2 else 0)
  rw [←sum_filter,h] at e
  exact e.symm

lemma aim_cost (hz : d.Reach z) (he : z.used = univ)
    (low : ∀ M ∈ lowBuckets v H, z.total M ≤ 3)
    (ha : ∀ i, z.aim i v → Heil.share H i v ∨ ∃ r, (r,i) ∈ U ∧ z.hit r) :
    (∑ i ∈ z.used, if z.A v ∅ i then fee (z.pay i) else 0) ≤
      (2*(H:ℝ)+1)^2*6 + 11/10 * ∑ p ∈ U, z.X p.1 * z.pay p.2 := by
  let small := fun i M => if i ∈ (M : Finset (Site n)) then fee (z.pay i) else 0
  let large := fun i r => if (r,i) ∈ U then z.X r * z.pay i else 0
  have point (i) (hi : i ∈ z.used) :
      (if z.A v ∅ i then fee (z.pay i) else 0) ≤
      (∑ M ∈ lowBuckets v H, small i M) + 11/10 * ∑ r, large i r := by
    have s0 (M : Finset (Site n)) (_ : M ∈ lowBuckets v H) : 0 ≤ small i M := by
      unfold small; split
      · exact (hz.fees i hi).1
      · exact le_rfl
    have l0 (r : Site n) (_ : r ∈ univ) : 0 ≤ large i r := by
      unfold large Book.X; split
      · apply mul_nonneg _ (hz.bounds i hi).1
        split <;> norm_num
      · exact le_rfl
    have s1 := sum_nonneg s0
    have l1 := mul_nonneg (show (0:ℝ) ≤ 11/10 by norm_num) (sum_nonneg l0)
    split
    · rename_i h
      rcases ha i h.1 with s|⟨r,hr,b⟩
      · have ne : i ≠ v := by
          obtain ⟨a,_,_,_,_,e,_,_⟩ := hz.origin i hi
          exact Ne.symm (show d.targets a i v by rw [←e]; exact h.1).2.1
        obtain ⟨M,hm,him,_⟩ := share_bucket ne s
        apply le_add_of_le_of_nonneg _ l1
        simpa [small,him] using single_le_sum s0 hm
      · apply le_add_of_nonneg_of_le s1
        apply (hz.fees i hi).2.trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa [large,hr,Book.X,b] using single_le_sum l0 (mem_univ r)
    · exact add_nonneg s1 l1
  apply (sum_le_sum point).trans
  rw [sum_add_distrib,sum_comm,←mul_sum]
  apply add_le_add
  · have h : (∑ M ∈ lowBuckets v H, z.total M) ≤ ∑ _M ∈ lowBuckets v H, (3:ℝ) :=
      sum_le_sum low
    apply h.trans
    rw [sum_const,nsmul_eq_mul]
    have e : ((lowBuckets v H).card:ℝ) ≤ (2*(H:ℝ)+1)^2*2 := by
      exact_mod_cast lowBuckets_card v H
    linarith only [e]
  · unfold large
    rw [he,pair_sum]

def cutRoom (H n : ℕ) : Prop := 1000*((2*(H:ℝ)+1)^2 + 1) ≤ Real.log n

theorem eventually_cutRoom (H : ℕ) : ∀ᶠ n : ℕ in atTop, cutRoom H n := by
  have t : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact t.eventually (eventually_ge_atTop _)

theorem cut (hs : cutRoom H n) (hz : d.Reach z) (he : z.used = univ)
    (hm : d.m = 1001/(1000*(n:ℝ))) (hb : d.β = (n:ℝ)^(-1/10:ℝ))
    (low : ∀ M ∈ lowBuckets v H, z.total M ≤ 3)
    (ha : ∀ i, z.aim i v → Heil.share H i v ∨ ∃ r, (r,i) ∈ U ∧ z.hit r)
    (h : d.β < z.q d.m v) :
    78/100 * Real.log n ≤ ∑ p ∈ U, z.X p.1 * z.pay p.2 := by
  have hn := Nat.zero_lt_of_lt v.1.isLt
  have np : (0:ℝ) < n := by positivity
  have m2 : d.m ≤ 2/(n:ℝ) := by
    rw [hm,div_le_div_iff₀ (by positivity) np]
    linarith
  have h' := h.trans_le (Book.weight_le_exp d.pos.le v ∅)
  have ep := h'.trans_le (mul_le_mul_of_nonneg_right m2 (Real.exp_pos _).le)
  rw [hb] at ep
  have log := Real.log_lt_log (by positivity) ep
  rw [Real.log_rpow np,Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_div (by positivity) np.ne'] at log
  unfold cutRoom at hs
  have w := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [hs,w,log,aim_cost hz he low ha,sq_nonneg (2*(H:ℝ)+1)]
end
end Heil.Risk
