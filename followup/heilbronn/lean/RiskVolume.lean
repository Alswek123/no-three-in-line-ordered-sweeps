import GeoPrice
import Mathlib.Tactic.FieldSimp

namespace Heil.Risk
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n B H R K : ℕ} {S : Finset (Site n)} {v i r : Site n} {m : ℝ}

def wit (B R : ℕ) (v i : Site n) : Finset (Site n) :=
  univ.filter fun r => r ≠ i ∧ r ≠ v ∧ (area i r v).natAbs ≤ B ∧
    (area i r v = 0 ∨ (R < height v i ∧ R < height v r ∧ R < height i r))

def vol (B H R : ℕ) (m : ℝ) (S : Finset (Site n)) (v i : Site n) : ℝ :=
  (if height v i ≤ H then 1 else 0) + ∑ r ∈ wit B R v i, if r ∈ S then 1 else m

def vCap (B H K : ℕ) : ℝ := H + 1 + K*3 + (2*(B:ℝ)+1)*4

lemma vCap_pos (B H K : ℕ) : 0 < vCap B H K := by unfold vCap; positivity

lemma vol_nonneg (hm : 0 ≤ m) (S : Finset (Site n)) (v i : Site n) :
    0 ≤ vol B H R m S v i := by
  unfold vol
  refine add_nonneg ?_ (sum_nonneg ?_)
  · split <;> norm_num
  · intro _ _
    split <;> positivity

lemma wit_card (B R : ℕ) (hvi : v ≠ i) :
    (wit B R v i).card ≤ (2*B+1)*(n/height v i+1) := by
  have sub : wit B R v i ⊆ (offsets B).biUnion (areaFiber v i) := by
    intro t h
    have e := (mem_filter.mp h).2.2.2.1
    rw [show area i t v = area v i t by unfold area; ring] at e
    exact mem_biUnion.mpr ⟨_,offsets_mem e,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le_card_mul _ _ (n/height v i+1) _).trans
  · exact Nat.mul_le_mul_right _ (offsets_card B)
  · intro z _
    exact (areaFiber_card hvi z).trans (Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _)))

lemma fresh_vol (B R : ℕ) (hm : 0 ≤ m) (hn : m*n ≤ 2) (hvi : v ≠ i) :
    (wit B R v i).card * m ≤ (2*(B:ℝ)+1)*4 * (1/(height v i:ℝ)) := by
  have hp := height_pos hvi
  have ht := height_lt v i
  have ha : (wit B R v i).card * height v i ≤ (2*B+1)*(2*n) := by
    apply (Nat.mul_le_mul_right _ (wit_card B R hvi)).trans
    rw [Nat.mul_assoc,Nat.add_mul (n/height v i),one_mul]
    apply Nat.mul_le_mul_left
    have := Nat.div_mul_le_self n (height v i)
    omega
  have hr : ((wit B R v i).card:ℝ)*height v i ≤ (2*(B:ℝ)+1)*(2*n) := by exact_mod_cast ha
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hr hm,
    mul_le_mul_of_nonneg_right hn (show 0 ≤ 2*(2*(B:ℝ)+1) by positivity)]

theorem vol_le (hm : 0 ≤ m) (hn : m*n ≤ 2) (hs : S.card ≤ K*3) (hvi : v ≠ i) :
    vol B H R m S v i ≤ vCap B H K := by
  have hz := fresh_vol B R hm hn hvi
  have ht : ((wit B R v i).card:ℝ)*m ≤ (2*(B:ℝ)+1)*4 := by
    have hp := height_pos hvi
    exact hz.trans (mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hp)))
  unfold vol
  rw [sum_ite, sum_const, sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have hsub : ((wit B R v i).filter fun t => t ∈ S) ⊆ S := fun _ h => (mem_filter.mp h).2
  have ho : (((wit B R v i).filter fun t => t ∈ S).card:ℝ) ≤ K*3 := by
    exact_mod_cast (card_le_card hsub).trans hs
  have hnew := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le (wit B R v i) (fun t => t ∉ S))) hm).trans ht
  unfold vCap
  split <;> linarith only [ho,hnew,Nat.cast_nonneg (α:=ℝ) H]

def bonus (B R : ℕ) (S : Finset (Site n)) (v : Site n) :=
  (S.erase v).biUnion fun r => if R < height v r then nearFiber B v r else ∅

lemma bonus_card (B : ℕ) (hr : 0 < R) (S : Finset (Site n)) (v : Site n) :
    (bonus B R S v).card ≤ S.card * (2*B*(n/R+1)) := by
  apply (card_biUnion_le_card_mul _ _ (2*B*(n/R+1)) _).trans
  · exact Nat.mul_le_mul_right _ card_erase_le
  · intro t ht
    split
    · rename_i h
      apply (nearFiber_card (Ne.symm (mem_erase.mp ht).1) B).trans
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.div_le_div_left h.le hr))
    · simp

lemma old_wit (hs : r ∈ S) (h : r ∈ wit B R v i) :
    special S v i ∨ i ∈ bonus B R S v := by
  obtain ⟨_,hne,hb,h'⟩ := (mem_filter.mp h).2
  have e : area i r v = - area v r i := by unfold area; ring
  rcases h' with h0|h0
  · exact Or.inl ⟨r,hs,hne.symm,geo_mem_line.mpr (by omega)⟩
  · by_cases hz : area i r v = 0
    · exact Or.inl ⟨r,hs,hne.symm,geo_mem_line.mpr (by omega)⟩
    · refine Or.inr (mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨hne,hs⟩,?_⟩)
      rw [if_pos h0.2.1]
      exact mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩

theorem vol_charge (hm : 0 ≤ m) (hn : m*n ≤ 2) (hs : S.card ≤ K*3) (hvi : v ≠ i)
    (hb : i ∉ bonus B R S v) :
    vol B H R m S v i ≤ vCap B H K * pCharge S v i := by
  unfold pCharge
  split
  · rw [mul_one]
    exact vol_le hm hn hs hvi
  rename_i hsp
  have absent (r) (h : r ∈ wit B R v i) : r ∉ S := by
    intro g
    exact hb ((old_wit g h).resolve_left hsp)
  have hp := height_pos hvi
  unfold vol
  rw [sum_congr rfl (fun r h => if_neg (absent r h) :
      ∀ r ∈ wit B R v i, (if r ∈ S then (1:ℝ) else m) = m),sum_const,nsmul_eq_mul]
  have small : (if height v i ≤ H then (1:ℝ) else 0) ≤ H * (1/(height v i:ℝ)) := by
    split
    · rename_i h
      rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast h
    · positivity
  apply (add_le_add small (fresh_vol B R hm hn hvi)).trans
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold vCap; linarith [Nat.cast_nonneg (α:=ℝ) K])
    (by positivity)
end
end Heil.Risk

