import MomAccount

namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {Ω V : Type*} [DecidableEq V] {X Y : V → Ω → ℝ} {m β : ℝ}
variable {I : Finset V} {U W : V → Finset V} {p q : V → Prop}
variable {A C d D G : ℝ} {K : ℕ} {E : (Ω → ℝ) → ℝ}

lemma ticket_charge (T : Trials X Y m β) (S : Finset V) {i : V}
    (p q : V → Prop) (hu : i ∉ U i) (hw : i ∉ W i) :
    (∑ r ∈ offered U p i, ∑ s ∈ offered W q i, T.atoms.price S (ticket i r s)) ≤
      (if i ∈ S then β else m) * (side (cost m S) U p i * side (cost m S) W q i +
        ((U i ∩ W i).card : ℝ) * m) := by
  refine le_trans (sum_le_sum fun r _ => sum_le_sum fun s _ => ticket_price T S i r s) ?_
  simp_rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [overlap_sum hw, ← side_sum _ hu, ← side_sum _ hw]

lemma dual_sum {S : Finset V} (hm : 0 ≤ m) (hβ : 0 ≤ β)
    (hC : 0 ≤ C) (hs : S.card ≤ K * 3)
    (costs : V → ℝ) (hc : ∀ i ∈ I, 0 ≤ costs i)
    (hb : ∀ i ∈ I, costs i ≤ C) (h : (∑ i ∈ I, costs i) ≤ D) :
    (∑ i ∈ I, (if i ∈ S then β else m) * costs i) ≤
      (K*3:ℝ) * β * C + m * D := by
  calc
    _ ≤ ∑ i ∈ I, ((if i ∈ S then β * C else 0) + m * costs i) := by
      apply sum_le_sum
      intro i hi
      split
      · exact (mul_le_mul_of_nonneg_left (hb i hi) hβ).trans
          (le_add_of_nonneg_right (mul_nonneg hm (hc i hi)))
      · rw [zero_add]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_assoc]
      refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hβ) hC)
        (mul_le_mul_of_nonneg_left h hm)
      have hsub : I.filter (fun i => i ∈ S) ⊆ S := fun _ hi => (mem_filter.mp hi).2
      exact_mod_cast (card_le_card hsub).trans hs

/-- A repeated centre uses β, two distinct witnesses use the product of the
side prices, and a common witness costs an extra m. -/
def guardBudget (m β C D G : ℝ) (K : ℕ) : ℝ :=
  (K*3:ℝ) * β * (C^2 + C) + m * (D + G * m)

def Both (I : Finset V) (U W : V → Finset V) := ∑ i ∈ I, ((U i ∩ W i).card : ℝ)

lemma account_price (T : Trials X Y m β) (hC : 0 ≤ C)
    (hu : ∀ i ∈ I, i ∉ U i) (hw : ∀ i ∈ I, i ∉ W i)
    {S : Finset V} (hs : S.card ≤ K * 3)
    (uCap : ∀ i ∈ I, side (cost m S) U p i ≤ C)
    (wCap : ∀ i ∈ I, side (cost m S) W q i ≤ C)
    (dual : (∑ i ∈ I, side (cost m S) U p i * side (cost m S) W q i) ≤ D)
    (over : Both I U W ≤ G) (hm1 : m ≤ 1) :
    (∑ g ∈ names I (offered U p) (offered W q), T.atoms.price S (tickets g))
      ≤ guardBudget m β C D G K := by
  have hm := T.hm
  have hc (r : V) : 0 ≤ cost m S r := by unfold cost; split <;> positivity
  rw [names_sum]
  refine le_trans (sum_le_sum fun i hi => ticket_charge T S p q (hu i hi) (hw i hi)) ?_
  unfold guardBudget
  apply dual_sum hm T.hb (by positivity) hs
  · exact fun i _ => add_nonneg (mul_nonneg (side_pos hc _ _ _) (side_pos hc _ _ _))
      (mul_nonneg (by positivity) hm)
  · intro i hi
    rw [sq]
    refine add_le_add (mul_le_mul (uCap i hi) (wCap i hi) (side_pos hc _ _ _) hC) ?_
    refine le_trans ?_ (uCap i hi)
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_add_of_nonneg_of_le
    · split <;> positivity
    · have hsub : U i ∩ W i ⊆ U i := inter_subset_left
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hc r))
      intro r _
      unfold cost
      split <;> first | exact hm1 | exact le_rfl
  · rw [sum_add_distrib, ← sum_mul]
    exact add_le_add dual (mul_le_mul_of_nonneg_right over hm)

end
end Heil.Mom
