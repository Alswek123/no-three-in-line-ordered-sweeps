import RiskException
import GeoPencil
import MomRegular

namespace Heil.Rate
open Risk
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n B H K : ℕ} {v : Site n} {m : ℝ} {U : Finset (Site n × Site n)}


def degree (U : Finset (Site n × Site n)) : Prop :=
  ∀ (T : Finset (Site n × Site n)), T ⊆ U →
    ∀ (S : Finset (Site n)), (∀ p ∈ T, p.1 ∈ S ∨ p.2 ∈ S) →
      T.card ≤ S.card * (2 * (5 * n))

lemma exceptional_count (hd : degree U) {S : Finset (Site n)} (hs : S.card ≤ K*2)
    (hu : U ⊆ badPairs B v)
    (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ H < height p.1 p.2)
    (he : ∀ p ∈ U, ¬ Mom.regular (close H) v S p) :
    U.card ≤ (K*2+1)*(((2*H+1)^2+1)*n)*(2*((2*2+1)*n)) := by
  apply (hd U Subset.rfl (shadow H v S) _).trans
  · exact Nat.mul_le_mul_right _ (shadow_card H v hs)
  · rintro ⟨i,j⟩ h
    exact exception_in_shadow S (hu h) (hh _ h) (he _ h)

lemma price_bound (hd : degree U) (hm : 0 ≤ m) (S : Finset (Site n)) :
    (∑ p ∈ U, (if p.1 ∈ S then (1:ℝ) else m) * (if p.2 ∈ S then (1:ℝ) else m)) ≤
      U.card * m^2 + (S.card * (2*((2*(2:ℝ)+1)*n))) * m + (S.card:ℝ)^2 := by
  have h1 : (U.filter fun p => p.1 ∈ S ∨ p.2 ∈ S).card ≤ S.card * (2*((2*2+1)*n)) :=
    hd _ (filter_subset _ _) S (fun _ h => (mem_filter.mp h).2)
  have h2 : (U.filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card ≤ S.card^2 := by
    rw [sq,←card_product]
    exact card_le_card (fun _ h => mem_product.mpr (mem_filter.mp h).2)
  calc
    _ ≤ ∑ p ∈ U, ((m^2 + if p.1 ∈ S ∨ p.2 ∈ S then m else 0) +
                      if p.1 ∈ S ∧ p.2 ∈ S then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro p _
      by_cases h : p.1 ∈ S <;> by_cases k : p.2 ∈ S <;> simp [h,k,sq] <;> nlinarith
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,sum_const,
        sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h1) hm)) (by exact_mod_cast h2)

theorem exceptional (hd : degree U) (K : ℕ) (hm : 0 ≤ m) (hn : m * n ≤ 2)
    (hu : U ⊆ badPairs B v)
    (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ H < height p.1 p.2)
    (S : Finset (Site n)) (hs : S.card ≤ K * 2) :
    (∑ p ∈ U with ¬ Mom.regular (close H) v S p,
      (if p.1 ∈ S then (1:ℝ) else m) * (if p.2 ∈ S then (1:ℝ) else m)) ≤
    allowance 2 H K := by
  let T := U.filter (fun p => ¬ Mom.regular (close H) v S p)
  have ht : T ⊆ U := filter_subset _ _
  apply (price_bound (U:=T) (fun _ h => hd _ (h.trans ht)) hm S).trans
  have hc : (T.card:ℝ) ≤ (K*2+1:ℝ)*(((2*H+1)^2+1)*n)*(2*((2*2+1)*n)) := by
    exact_mod_cast exceptional_count (U:=T) (fun _ h => hd _ (h.trans ht)) hs (ht.trans hu) (fun p hp => hh _ (ht hp))
      (fun _ hp => (mem_filter.mp hp).2)
  have s : (S.card:ℝ) ≤ K*2 := by exact_mod_cast hs
  unfold allowance
  refine add_le_add (add_le_add ?_ ?_) (pow_le_pow_left₀ (by positivity) s _)
  · apply (mul_le_mul_of_nonneg_right hc (sq_nonneg m)).trans
    have hsq : (m*n)^2 ≤ 4 := by nlinarith [show 0 ≤ m*n by positivity]
    apply le_trans _ (mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ (K*2+1:ℝ)*((2*H+1)^2+1)*(2*(2*2+1)) by positivity))
    exact le_of_eq (by ring)
  · have t := mul_le_mul_of_nonneg_right s (show 0 ≤ 2*((2*(2:ℝ)+1)*n) by positivity)
    apply (mul_le_mul_of_nonneg_right t hm).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hn
      (show 0 ≤ (K*2:ℝ)*(2*(2*2+1)) by positivity))
    exact le_of_eq (by ring)

end
end Heil.Rate



