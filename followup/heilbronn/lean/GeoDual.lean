import GeoPrice

namespace Heil
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
noncomputable section
variable {n R : ℕ} {v w i : Site n} {L : Finset (Site n)} {S : Finset (Site n)}

def qFans (S : Finset (Site n)) (R : ℕ) (v : Site n) :=
  lowPencil v R ∪ extraPencil S v

def qSmall (S : Finset (Site n)) (R : ℕ) (v i : Site n) :=
  height v i ≤ R ∨ special S v i

theorem qFans_card (S : Finset (Site n)) (R : ℕ) (v : Site n) :
    (qFans S R v).card ≤ (2*R+1)^2 + S.card := by
  exact (card_union_le _ _).trans (Nat.add_le_add (lowPencil_card v R) (extraPencil_card S v))

theorem qFans_line (h : L ∈ qFans S R v) : ∃ t, v ≠ t ∧ line v t = L := by
  rcases mem_union.mp h with a|b
  · obtain ⟨j,hvj,_,rfl⟩ := lowPencil_mem.mp a
    exact ⟨j,hvj,rfl⟩
  · obtain ⟨j,_,hvj,rfl⟩ := extraPencil_mem.mp b
    exact ⟨j,hvj,rfl⟩

theorem qSmall_mem (hvi : v ≠ i) (h : qSmall S R v i) :
    ∃ L ∈ qFans S R v, i ∈ L := by
  rcases h with h|⟨j,hj,hvj,h⟩
  · exact ⟨line v i,mem_union.mpr (Or.inl (lowPencil_mem.mpr ⟨i,hvi,h,rfl⟩)),geo_line_end v i⟩
  · exact ⟨line v j,mem_union.mpr (Or.inr (extraPencil_mem.mpr ⟨j,hj,hvj,rfl⟩)),h⟩

theorem geo_small_collisions (S : Finset (Site n)) (R : ℕ) (hvw : v ≠ w) :
    ((univ \ line v w).filter fun i => qSmall S R v i ∧ qSmall S R w i).card ≤
      ((2*R+1)^2 + S.card)^2 := by
  let f := fun p : Finset (Site n) × Finset (Site n) => (p.1 ∩ p.2) \ line v w
  let s := qFans S R v ×ˢ qFans S R w
  have incl : ((univ \ line v w).filter fun i => qSmall S R v i ∧ qSmall S R w i) ⊆
      s.biUnion f := by
    intro i hi
    obtain ⟨a,b,c⟩ := mem_filter.mp hi
    have he := (mem_sdiff.mp a).2
    have hv : v ≠ i := by rintro rfl; exact he (geo_line_start v w)
    have hw : w ≠ i := by rintro rfl; exact he (geo_line_end v w)
    obtain ⟨L,hL,hLi⟩ := qSmall_mem hv b
    obtain ⟨M,hM,hMi⟩ := qSmall_mem hw c
    exact mem_biUnion.mpr ⟨(L,M),mem_product.mpr ⟨hL,hM⟩,
      mem_sdiff.mpr ⟨mem_inter.mpr ⟨hLi,hMi⟩,he⟩⟩
  have t : ∀ p ∈ s, (f p).card ≤ 1 := by
    rintro ⟨L,M⟩ hp
    obtain ⟨hL,hM⟩ := mem_product.mp hp
    obtain ⟨j,hvj,rfl⟩ := qFans_line hL
    obtain ⟨k,hwk,rfl⟩ := qFans_line hM
    dsimp [f]
    by_cases e : line v j = line w k
    · have h : w ∈ line v j := by rw [e]; exact geo_line_start _ _
      have eq := geo_same_line hvj hvw h
      rw [←e,inter_self,eq]
      simp
    · exact (card_le_card sdiff_subset).trans (geo_inter_card hvj hwk e)
  apply ((card_le_card incl).trans (card_biUnion_le_card_mul s f 1 t)).trans
  unfold s
  rw [mul_one,card_product,sq]
  exact Nat.mul_le_mul (qFans_card S R v) (qFans_card S R w)

theorem pCharge_remote (hR : 0 < R) (h : ¬qSmall S R v i) :
    pCharge S v i ≤ 1/(R:ℝ) := by
  have ha : ¬special S v i := fun a => h (Or.inr a)
  have hb : R < height v i := lt_of_not_ge (fun a => h (Or.inl a))
  rw [pCharge,if_neg ha]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hb.le)

theorem pCharge_dual (S : Finset (Site n)) (hvw : v ≠ w) (hR : 0 < R) :
    (∑ i ∈ univ \ line v w, pCharge S v i * pCharge S w i) ≤
      (((2*R+1)^2+S.card:ℕ):ℝ)^2 + 2*((S.card:ℝ)*n + 24*n*(1+Real.log n))/R := by
  let U := univ \ line v w
  have est : ∀ i ∈ U, pCharge S v i * pCharge S w i ≤
      (if qSmall S R v i ∧ qSmall S R w i then (1:ℝ) else 0) +
        (pCharge S v i + pCharge S w i) / R := by
    intro i _
    have a := pCharge_nonneg S v i
    have b := pCharge_nonneg S w i
    split
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact (mul_le_of_le_one_right a (pCharge_le_one S w i)).trans (pCharge_le_one S v i)
    · rename_i hn
      rw [zero_add]
      rcases not_and_or.mp hn with hn|hn
      · apply (mul_le_mul_of_nonneg_right (pCharge_remote hR hn) b).trans
        rw [one_div,mul_comm,←div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_left a) (by positivity)
      · apply (mul_le_mul_of_nonneg_left (pCharge_remote hR hn) a).trans
        rw [one_div,←div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right b) (by positivity)
  apply (sum_le_sum est).trans
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one,
    two_mul ((S.card:ℝ)*n + 24*n*(1+Real.log n))]
  apply add_le_add
  · exact_mod_cast geo_small_collisions S R hvw
  · simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib]
    have h : ∀ u : Site n, (∑ i ∈ U, pCharge S u i) ≤
        (S.card:ℝ)*n + 24*n*(1+Real.log n) := by
      intro u
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        pCharge_nonneg _ _ _)).trans (pCharge_sum S u)
    exact mul_le_mul_of_nonneg_right (add_le_add (h v) (h w)) (by positivity)

end
end Heil

