import GeoTail
import RiskDivisors

namespace Heil
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
noncomputable section
variable {n h R : ℕ} {v w i j : Site n} {L : Finset (Site n)}

theorem geo_height_layer_card (v : Site n) (hp : 0 < h) (hn : h ≤ n) :
    ((univ.erase v).filter fun i => height v i = h).card ≤ 24*n := by
  have s : ((univ.erase v).filter fun i => height v i = h) ⊆
      (pencil v h).biUnion id := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have vi := Ne.symm (mem_erase.mp a).1
    exact mem_biUnion.mpr ⟨line v i,b ▸ pencil_line vi,geo_line_end v i⟩
  have t : ∀ L ∈ pencil v h, (id L).card ≤ n/h+1 := by
    intro L hL
    obtain ⟨j,hvj,rfl,rfl⟩ := pencil_mem.mp hL
    exact line_card_height hvj
  apply ((card_le_card s).trans (card_biUnion_le_card_mul _ _ _ t)).trans
  apply (Nat.mul_le_mul_right _ (pencil_card_linear v hp)).trans
  rw [mul_assoc,mul_add,mul_one,mul_comm h]
  have := Nat.div_mul_le_self n h
  omega

theorem geo_height_sum (v : Site n) :
    (∑ i ∈ univ.erase v, 1/(height v i:ℝ)) ≤ 24*n*(1+Real.log n) := by
  have pn : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  have f : ∀ i ∈ univ.erase v, height v i ∈ Icc 1 n :=
    fun i hi => mem_Icc.mpr ⟨height_pos (Ne.symm (mem_erase.mp hi).1),(height_lt _ _).le⟩
  rw [←sum_fiberwise_of_maps_to f]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Risk.H_bound pn)
    (show 0 ≤ (24:ℝ)*n by positivity))
  rw [Risk.harmonic,mul_sum]
  apply sum_le_sum
  intro h hh
  have eq : ∀ i ∈ (univ.erase v).filter (fun i => height v i = h),
      1/(height v i:ℝ) = 1/(h:ℝ) := by
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast geo_height_layer_card v (mem_Icc.mp hh).1 (mem_Icc.mp hh).2

def special (S : Finset (Site n)) (v i : Site n) := ∃ t ∈ S, v ≠ t ∧ i ∈ line v t

def pCharge (S : Finset (Site n)) (v i : Site n) : ℝ :=
  if special S v i then 1 else 1 / (height v i : ℝ)

def extraPencil (S : Finset (Site n)) (v : Site n) :=
  (S.erase v).image (line v)

theorem extraPencil_mem {S : Finset (Site n)} :
    L ∈ extraPencil S v ↔ ∃ t ∈ S, v ≠ t ∧ line v t = L := by
  constructor
  · intro hL
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hL
    exact ⟨t,(mem_erase.mp ht).2,Ne.symm (mem_erase.mp ht).1,rfl⟩
  · rintro ⟨t,ht,hv,rfl⟩
    exact mem_image.mpr ⟨t,mem_erase.mpr ⟨hv.symm,ht⟩,rfl⟩

theorem extraPencil_card (S : Finset (Site n)) (v : Site n) :
    (extraPencil S v).card ≤ S.card := card_image_le.trans card_erase_le

theorem special_card (S : Finset (Site n)) (v : Site n) :
    (univ.filter (special S v)).card ≤ S.card*n := by
  have s : univ.filter (special S v) ⊆ (extraPencil S v).biUnion id := by
    intro i hi
    obtain ⟨t,ht,hv,h⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨line v t,extraPencil_mem.mpr ⟨t,ht,hv,rfl⟩,h⟩
  apply (card_le_card s).trans
  apply (card_biUnion_le_card_mul _ _ n _).trans
  · exact Nat.mul_le_mul_right _ (extraPencil_card S v)
  · intro M hM
    obtain ⟨j,_,hvj,rfl⟩ := extraPencil_mem.mp hM
    exact line_card hvj


theorem pCharge_nonneg (S : Finset (Site n)) (v i : Site n) : 0 ≤ pCharge S v i := by
  unfold pCharge
  split <;> positivity

theorem pCharge_le_one (S : Finset (Site n)) (v i : Site n) : pCharge S v i ≤ 1 := by
  unfold pCharge
  split
  · exact le_rfl
  · by_cases hv : v = i
    · subst i
      simp [height,dist,gap]
    · have hp := height_pos hv
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hp)

theorem pCharge_sum (S : Finset (Site n)) (v : Site n) :
    (∑ i, pCharge S v i) ≤ (S.card:ℝ)*n + 24*n*(1+Real.log n) := by
  calc
    _ ≤ ∑ i : Site n, ((if special S v i then (1:ℝ) else 0) + 1/(height v i:ℝ)) := by
      apply sum_le_sum
      intro i _
      unfold pCharge
      split
      · exact le_add_of_nonneg_right (by positivity)
      · exact (zero_add _).symm.le
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      apply add_le_add
      · exact_mod_cast special_card S v
      · rw [←add_sum_erase _ _ (mem_univ v),show 1/(height v v:ℝ) = 0 by simp [height,dist,gap],
          zero_add]
        exact geo_height_sum v
end
end Heil

