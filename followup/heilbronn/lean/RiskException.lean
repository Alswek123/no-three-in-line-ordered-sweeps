import RiskFibre
import GeoPencil
import MomRegular

namespace Heil.Risk
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n B H K : ℕ} {v : Site n} {m : ℝ} {U : Finset (Site n × Site n)}

def close (H : ℕ) (i j : Site n) : Prop := height i j ≤ H

def shadow (H : ℕ) (v : Site n) (S : Finset (Site n)) : Finset (Site n) :=
  (insert v S).biUnion (fun w => insert w ((lowPencil w H).biUnion id))

lemma shadow_mem {S : Finset (Site n)} {i w : Site n} (hw : w ∈ insert v S)
    (h : close H i w) : i ∈ shadow H v S := by
  refine mem_biUnion.mpr ⟨w,hw,mem_insert.mpr ?_⟩
  by_cases e : i = w
  · exact Or.inl e
  unfold close at h
  rw [geo_height_comm] at h
  exact Or.inr (mem_biUnion.mpr ⟨line w i, lowPencil_mem.mpr ⟨i,Ne.symm e,h,rfl⟩,geo_line_end w i⟩)

lemma shadow_card (H : ℕ) (v : Site n) {S : Finset (Site n)} (hs : S.card ≤ K * 2) :
    (shadow H v S).card ≤ (K*2+1)*(((2*H+1)^2+1)*n) := by
  apply (card_biUnion_le_card_mul _ _ (((2*H+1)^2+1)*n) _).trans
  · exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.succ_le_succ hs))
  · intro i _
    apply (card_insert_le _ _).trans
    have hp := lowPencil_union_card i H
    have hn := v.1.isLt
    rw [Nat.add_mul,one_mul]
    omega

lemma exception_in_shadow (S : Finset (Site n)) {i j : Site n} (h : (i,j) ∈ badPairs B v)
    (hp : area i j v = 0 ∨ H < height i j)
    (he : ¬ Mom.regular (close H) v S (i,j)) :
    i ∈ shadow H v S ∨ j ∈ shadow H v S := by
  by_contra! e
  have lo (w : Site n) (hw : w ∈ insert v S) : ¬ close H i w ∧ ¬ close H j w :=
    ⟨fun h' => e.1 (shadow_mem hw h'), fun h' => e.2 (shadow_mem hw h')⟩
  have t := lo v (mem_insert_self _ _)
  apply he
  refine ⟨?_, t.1,t.2,fun w hw => lo w (mem_insert_of_mem hw)⟩
  change ¬ height i j ≤ H
  rcases hp with z|z
  · obtain ⟨a,b,_⟩ := distinct h
    rw [geo_height_eq a b (geo_mem_line.mpr z)]
    exact t.1
  · exact not_le.mpr z

lemma exceptional_count {S : Finset (Site n)} (hs : S.card ≤ K*2)
    (hu : U ⊆ badPairs B v)
    (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ H < height p.1 p.2)
    (he : ∀ p ∈ U, ¬ Mom.regular (close H) v S p) :
    U.card ≤ (K*2+1)*(((2*H+1)^2+1)*n)*(2*((2*B+1)*n)) := by
  apply (touches_card (shadow H v S) hu _).trans
  · exact Nat.mul_le_mul_right _ (shadow_card H v hs)
  · rintro ⟨i,j⟩ h
    exact exception_in_shadow S (hu h) (hh _ h) (he _ h)

lemma price_bound (hm : 0 ≤ m) (hu : U ⊆ badPairs B v) (S : Finset (Site n)) :
    (∑ p ∈ U, (if p.1 ∈ S then (1:ℝ) else m) * (if p.2 ∈ S then (1:ℝ) else m)) ≤
      U.card * m^2 + (S.card * (2*((2*(B:ℝ)+1)*n))) * m + (S.card:ℝ)^2 := by
  have h1 : (U.filter fun p => p.1 ∈ S ∨ p.2 ∈ S).card ≤ S.card * (2*((2*B+1)*n)) :=
    touches_card S ((filter_subset _ _).trans hu) (fun _ h => (mem_filter.mp h).2)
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

def allowance (B H K : ℕ) : ℝ :=
  (K*2+1:ℝ)*((2*H+1)^2+1)*(2*(2*B+1))*4 + (K*2)*(2*(2*B+1))*2 + (K*2:ℝ)^2

lemma allowance_nonneg (B H K : ℕ) : 0 ≤ allowance B H K := by unfold allowance; positivity

theorem exceptional (K : ℕ) (hm : 0 ≤ m) (hn : m * n ≤ 2)
    (hu : U ⊆ badPairs B v)
    (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ H < height p.1 p.2)
    (S : Finset (Site n)) (hs : S.card ≤ K * 2) :
    (∑ p ∈ U with ¬ Mom.regular (close H) v S p,
      (if p.1 ∈ S then (1:ℝ) else m) * (if p.2 ∈ S then (1:ℝ) else m)) ≤
    allowance B H K := by
  let T := U.filter (fun p => ¬ Mom.regular (close H) v S p)
  have ht : T ⊆ U := filter_subset _ _
  apply (price_bound hm (ht.trans hu) S).trans
  have hc : (T.card:ℝ) ≤ (K*2+1:ℝ)*(((2*H+1)^2+1)*n)*(2*((2*B+1)*n)) := by
    exact_mod_cast exceptional_count hs (ht.trans hu) (fun p hp => hh _ (ht hp))
      (fun _ hp => (mem_filter.mp hp).2)
  have s : (S.card:ℝ) ≤ K*2 := by exact_mod_cast hs
  unfold allowance
  refine add_le_add (add_le_add ?_ ?_) (pow_le_pow_left₀ (by positivity) s _)
  · apply (mul_le_mul_of_nonneg_right hc (sq_nonneg m)).trans
    have hsq : (m*n)^2 ≤ 4 := by nlinarith [show 0 ≤ m*n by positivity]
    apply le_trans _ (mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ (K*2+1:ℝ)*((2*H+1)^2+1)*(2*(2*B+1)) by positivity))
    exact le_of_eq (by ring)
  · have t := mul_le_mul_of_nonneg_right s (show 0 ≤ 2*((2*(B:ℝ)+1)*n) by positivity)
    apply (mul_le_mul_of_nonneg_right t hm).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hn
      (show 0 ≤ (K*2:ℝ)*(2*(2*B+1)) by positivity))
    exact le_of_eq (by ring)

end
end Heil.Risk

