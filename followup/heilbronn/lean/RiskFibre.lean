import Risk
import GeoIncidence

namespace Heil.Risk
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n B : ℕ} {v : Site n}

lemma distinct {i j : Site n} (h : (i,j) ∈ badPairs B v) :
    i ≠ j ∧ i ≠ v ∧ j ≠ v := by
  obtain ⟨hi,hj,_⟩ := (mem_filter.mp h).2
  change Before i j at hi
  change Before j v at hj
  unfold Before at hi hj
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> omega

def partners (B : ℕ) (v i : Site n) :=
  if v = i then ∅ else (offsets B).biUnion (areaFiber v i)

theorem partners_card (B : ℕ) (v i : Site n) : (partners B v i).card ≤ (2*B+1)*n := by
  unfold partners
  split
  · simp
  · rename_i ne
    apply (card_biUnion_le_card_mul _ _ n _).trans
    · exact Nat.mul_le_mul_right n (offsets_card B)
    · intro z _
      apply (areaFiber_card ne z).trans
      have hn := v.1.isLt
      have := Nat.div_le_self (n-1) (height v i)
      omega

lemma mem_partners {i j : Site n} (h : (i,j) ∈ badPairs B v) :
    j ∈ partners B v i ∧ i ∈ partners B v j := by
  obtain ⟨_,u,w⟩ := distinct h
  have z := (bad_order h).2.2
  unfold partners
  rw [if_neg u.symm, if_neg w.symm]
  constructor
  · refine mem_biUnion.mpr ⟨area v i j,offsets_mem ?_,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rwa [show area v i j = area i j v by unfold area; ring]
  · refine mem_biUnion.mpr ⟨area v j i,offsets_mem ?_,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rwa [show area v j i = -area i j v by unfold area; ring,Int.natAbs_neg]

theorem touches_card (S : Finset (Site n)) {U : Finset (Site n × Site n)}
    (hu : U ⊆ badPairs B v) (ht : ∀ p ∈ U, p.1 ∈ S ∨ p.2 ∈ S) :
    U.card ≤ S.card * (2 * ((2*B+1)*n)) := by
  let pool := fun i : Site n => (partners B v i).image (fun j => (i,j)) ∪
    (partners B v i).image (fun j => (j,i))
  have sub : U ⊆ S.biUnion pool := by
    rintro ⟨i,j⟩ h
    have hh := mem_partners (hu h)
    rcases ht _ h with e|e
    · exact mem_biUnion.mpr ⟨i,e,mem_union.mpr (Or.inl (mem_image_of_mem _ hh.1))⟩
    · exact mem_biUnion.mpr ⟨j,e,mem_union.mpr (Or.inr (mem_image_of_mem _ hh.2))⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le_card_mul
  intro i _
  unfold pool
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (partners_card B v i))
    (card_image_le.trans (partners_card B v i)))

end
end Heil.Risk
