import Grid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

namespace Heil
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n B : ℕ} {i j k : Site n} {S : Finset (Site n)}

def Safe (B : ℕ) (S : Finset (Site n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → B < (area i j k).natAbs

theorem Safe.subset {T : Finset (Site n)} (hs : Safe B S) (ht : T ⊆ S) : Safe B T :=
  fun i hi j hj k hk => hs i (ht hi) j (ht hj) k (ht hk)

theorem geo_compare (hne : i ≠ j) : Before i j ∨ Before j i := by
  by_contra h
  unfold Before at h
  exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem geo_sort3 (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Before i j ∧ Before j k) ∨ (Before i k ∧ Before k j) ∨
    (Before j i ∧ Before i k) ∨ (Before j k ∧ Before k i) ∨
    (Before k i ∧ Before i j) ∨ (Before k j ∧ Before j i) := by
  have a := geo_compare hij
  have b := geo_compare hik
  have c := geo_compare hjk
  unfold Before at *
  omega

theorem safe_of_before (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, Before i j → Before j k →
    B < (area i j k).natAbs) : Safe B S := by
  intro i hi j hj k hk hij hik hjk
  rcases geo_sort3 hij hik hjk with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact h i hi j hj k hk a b
  · rw [show area i j k = -area i k j by unfold area; ring, Int.natAbs_neg]
    exact h i hi k hk j hj a b
  · rw [show area i j k = -area j i k by unfold area; ring, Int.natAbs_neg]
    exact h j hj i hi k hk a b
  · rw [show area i j k = area j k i by unfold area; ring]
    exact h j hj k hk i hi a b
  · rw [show area i j k = area k i j by unfold area; ring]
    exact h k hk i hi j hj a b
  · rw [show area i j k = -area k j i by unfold area; ring, Int.natAbs_neg]
    exact h k hk j hj i hi a b

def detValues (S : Finset (Site n)) : Finset ℕ :=
  ((S ×ˢ S ×ˢ S).filter fun p =>
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2).image
      fun p => (area p.1 p.2.1 p.2.2).natAbs

theorem detValues_mem {z : ℕ} : z ∈ detValues S ↔
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (area i j k).natAbs = z := by
  constructor
  · intro hz
    obtain ⟨⟨i,j,k⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b,c,d⟩ := mem_filter.mp hp
    obtain ⟨hi,hjk⟩ := mem_product.mp a
    exact ⟨i,hi,j,(mem_product.mp hjk).1,k,(mem_product.mp hjk).2,b,c,d,rfl⟩
  · rintro ⟨i,hi,j,hj,k,hk,a,b,c,rfl⟩
    exact mem_image.mpr ⟨(i,j,k),mem_filter.mpr
      ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩,a,b,c⟩,rfl⟩

theorem detValues_nonempty (h : 2 < S.card) : (detValues S).Nonempty := by
  obtain ⟨i,hi,j,hj,k,hk,a,b,c⟩ := two_lt_card.mp h
  exact ⟨_,detValues_mem.mpr ⟨i,hi,j,hj,k,hk,a,b,c,rfl⟩⟩

/-- Minimum absolute integer determinant of three distinct points of S.
    It is defined to be zero when |S| < 3. -/
def minimumDet (S : Finset (Site n)) : ℕ :=
  if h : (detValues S).Nonempty then (detValues S).min' h else 0

/-- A248866 on n ≥ 3, extended by zero on smaller boards. -/
def score (n : ℕ) : ℕ :=
  ((univ : Finset (Site n)).powersetCard n).sup minimumDet

theorem lt_minimumDet_iff (h : 2 < S.card) : B < minimumDet S ↔ Safe B S := by
  have ne := detValues_nonempty h
  rw [minimumDet,dif_pos ne]
  constructor
  · intro hh i hi j hj k hk a b c
    exact hh.trans_le (min'_le _ _ (detValues_mem.mpr ⟨i,hi,j,hj,k,hk,a,b,c,rfl⟩))
  · intro hs
    obtain ⟨i,hi,j,hj,k,hk,a,b,c,e⟩ := detValues_mem.mp (min'_mem _ ne)
    exact (hs i hi j hj k hk a b c).trans_eq e

theorem lt_score_iff (hn : 2 < n) : B < score n ↔
    ∃ T : Finset (Site n), T.card = n ∧ Safe B T := by
  unfold score
  constructor
  · intro hs
    have sup : B+1 ≤ ((univ : Finset (Site n)).powersetCard n).sup minimumDet := hs
    obtain ⟨T,hT,hb⟩ := (Finset.le_sup_iff (by exact Nat.succ_pos B : ⊥ < B+1)).mp sup
    have hc := (mem_powersetCard.mp hT).2
    exact ⟨T,hc,(lt_minimumDet_iff (hn.trans_eq hc.symm)).mp hb⟩
  · rintro ⟨T,hT,hs⟩
    exact ((lt_minimumDet_iff (hn.trans_eq hT.symm)).mpr hs).trans_le
      (le_sup (f:=minimumDet) (mem_powersetCard.mpr ⟨subset_univ _,hT⟩))

theorem Safe.lt_score (hn : 2 < n) (hs : Safe B S) (hc : n ≤ S.card) : B < score n := by
  obtain ⟨T,hT,hc'⟩ := exists_subset_card_eq hc
  exact (lt_score_iff hn).mpr ⟨T,hc',hs.subset hT⟩

theorem tendsto_score_of_safe
    (hs : ∀ B : ℕ, ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Site n), n ≤ S.card ∧ Safe B S) :
    Tendsto score atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_gt_atTop (2:ℕ),hs B] with n hn h
  obtain ⟨S,hc,hs'⟩ := h
  exact (hs'.lt_score hn hc).le

theorem finite_score_of_tendsto (hs : Tendsto score atTop atTop) (B : ℕ) :
    Set.Finite {n : ℕ | score n = B} := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually (eventually_gt_atTop B))
  apply (Set.finite_Iio N).subset
  intro n hn
  exact lt_of_not_ge (fun e => (hN n e).ne' hn)

theorem score_consequences
    (hs : ∀ B : ℕ, ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Site n), n ≤ S.card ∧ Safe B S) :
    Tendsto score atTop atTop ∧ ∀ B, Set.Finite {n : ℕ | score n = B} :=
  ⟨tendsto_score_of_safe hs,finite_score_of_tendsto (tendsto_score_of_safe hs)⟩

end
end Heil
