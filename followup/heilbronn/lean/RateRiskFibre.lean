import RiskFibre

namespace Heil.RateRisk
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n B R : ℕ} {v i j : Site n}

def partners (B R : ℕ) (v i : Site n) : Finset (Site n) :=
  if v = i then ∅ else
    line v i ∪ (if R < height v i then nearFiber B v i else ∅)

lemma near_card (hBR : B ≤ R) (hvi : v ≠ i) (hr : R < height v i) :
    (nearFiber B v i).card ≤ 4*n := by
  have bh := hBR.trans hr.le
  have bn := bh.trans (height_lt v i).le
  have bq : n/height v i * B ≤ n :=
    (Nat.mul_le_mul_left _ bh).trans (Nat.div_mul_le_self n _)
  apply (nearFiber_card hvi B).trans
  rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_comm B (n/height v i)]
  omega

lemma partners_card (hBR : B ≤ R) (v i : Site n) :
    (partners B R v i).card ≤ 5*n := by
  unfold partners
  split
  · simp
  · rename_i ne
    have lt := line_card ne
    apply (card_union_le _ _).trans
    split
    · rename_i h
      have nt := near_card hBR ne h
      omega
    · simp only [card_empty]; omega

lemma mem_partner (h : v ≠ i) (hB : (area v i j).natAbs ≤ B)
    (he : area v i j = 0 ∨ R < height v i) :
    j ∈ partners B R v i := by
  rw [partners,if_neg h]
  by_cases e : area v i j = 0
  · exact mem_union.mpr (Or.inl (geo_mem_line.mpr e))
  · rw [if_pos (he.resolve_left e)]
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,Int.natAbs_pos.mpr e,hB⟩))

lemma mem_partners (h : (i,j) ∈ badPairs B v)
    (hh : area i j v = 0 ∨ R < height v i ∧ R < height v j) :
    j ∈ partners B R v i ∧ i ∈ partners B R v j := by
  obtain ⟨_,u,w⟩ := Risk.distinct h
  have z := (Risk.bad_order h).2.2
  have e : area v i j = area i j v := by unfold area; ring
  have f : area v j i = -area i j v := by unfold area; ring
  refine ⟨mem_partner u.symm (by rwa [e]) ?_, mem_partner w.symm (by rwa [f,Int.natAbs_neg]) ?_⟩
  · rw [e]; exact hh.imp_right And.left
  · rw [f,neg_eq_zero]; exact hh.imp_right And.right

theorem touches_card (S : Finset (Site n)) {U : Finset (Site n × Site n)} (hBR : B ≤ R)
    (hu : U ⊆ badPairs B v)
    (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ R < height v p.1 ∧ R < height v p.2)
    (ht : ∀ p ∈ U, p.1 ∈ S ∨ p.2 ∈ S) :
    U.card ≤ S.card * (2 * (5*n)) := by
  let pool := fun i : Site n => (partners B R v i).image (fun j => (i,j)) ∪
    (partners B R v i).image (fun j => (j,i))
  have sub : U ⊆ S.biUnion pool := by
    rintro ⟨i,j⟩ h
    have hp := mem_partners (hu h) (hh _ h)
    rcases ht _ h with e|e
    · exact mem_biUnion.mpr ⟨i,e,mem_union.mpr (Or.inl (mem_image_of_mem _ hp.1))⟩
    · exact mem_biUnion.mpr ⟨j,e,mem_union.mpr (Or.inr (mem_image_of_mem _ hp.2))⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le_card_mul
  intro i _
  unfold pool
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (partners_card hBR v i))
    (card_image_le.trans (partners_card hBR v i)))

end
end Heil.RateRisk
