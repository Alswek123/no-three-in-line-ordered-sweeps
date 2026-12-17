import PowLayers
/-! Universal lower bound for the exponent at which full size is attained. -/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


variable {F : ℤ → Pt}

lemma Graph.disjoint (h : Graph p a k F) (hp : p.Prime) :
    (range a : Set ℕ).PairwiseDisjoint (layer p a k F) := by
  intro i hi j hj ne
  apply Finset.disjoint_left.mpr
  intro l h1 h2
  obtain ⟨u,hu,hU⟩ := mem_biUnion.mp h1
  obtain ⟨v,hv,hV⟩ := mem_biUnion.mp h2
  obtain ⟨hx,nx,dx⟩ := inside hp (mem_range.mp hi) hu
  obtain ⟨hy,ny,dy⟩ := inside hp (mem_range.mp hj) hv
  have he := h.separate hp hx hy nx ny hU hV
  rcases lt_or_gt_of_ne ne with he'|he'
  · exact dx (he.symm ▸ dvd_mul_of_dvd_left (z_dvd p he') v)
  · exact dy (he ▸ dvd_mul_of_dvd_left (z_dvd p he') u)

theorem Graph.budget (h : Graph p a k F) (hp : p.Prime) (ha : 0 < a) :
    a*(p-1) ≤ k*(p-1) + 1 := by
  have hs : (range a).biUnion (layer p a k F) ⊆ pool p a k := by
    intro l hl
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hl
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hj
    exact (room_mem.mp hu).1
  have hb := (card_le_card hs).trans (pool_size hp ha k)
  rw [card_biUnion (h.disjoint hp)] at hb
  have ht : ∀ j ∈ range a, (p-1)*p^(a-1) ≤ (layer p a k F j).card :=
    fun _ hj => h.layer_bound hp (mem_range.mp hj)
  have e := (Finset.sum_le_sum ht).trans hb
  rw [sum_const,card_range,smul_eq_mul,← mul_assoc] at e
  exact Nat.le_of_mul_le_mul_right e (Nat.pow_pos hp.pos)

theorem necessary (hp : p.Prime) (ha : 0 < a) (h : NoThree (z p (a+k)) (z p a) S)
    (hc : S.card = 2*p^a) (hv : Valid (z p (a+k)) (z p a) S) :
    a*(p-1) ≤ k*(p-1) + 1 := by
  obtain ⟨F,hF⟩ := make_graph hp ha (cap_iff.mpr h) hc hv
  exact hF.budget hp ha

theorem odd_lower (hp : p.Prime) (hp' : 2 < p) (ha : 0 < a)
    (h : NoThree (z p (a+k)) (z p a) S)
    (hc : S.card = 2*p^a) (hv : Valid (z p (a+k)) (z p a) S) : 2*a ≤ a+k := by
  have e := necessary hp ha h hc hv
  by_contra! h'
  have h1 := Nat.mul_le_mul_right (p-1) (show k+1 ≤ a by omega)
  rw [Nat.add_mul,one_mul] at h1
  omega

theorem binary_lower (ha : 0 < a) (h : NoThree (z 2 (a+k)) (z 2 a) S)
    (hc : S.card = 2*2^a) (hv : Valid (z 2 (a+k)) (z 2 a) S) : 2*a-1 ≤ a+k := by
  have e := necessary Nat.prime_two ha h hc hv
  simp only [show 2-1=1 by decide,mul_one] at e
  omega

end TorusPower
