import GeoCount

namespace Heil
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {i j k l : Site n}

def spread (i j : Site n) : ℕ := Nat.gcd (gap i.1.val j.1.val) (gap i.2.val j.2.val)

theorem natAbs_gap (x y : ℕ) : ((y:ℤ) - x).natAbs = gap x y := by
  unfold gap
  omega

theorem geo_dist_pos (h : i ≠ j) : 0 < dist i j := by
  by_contra hp
  unfold dist gap at hp
  exact h (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem geo_dist_lt (i j : Site n) : dist i j < n := by
  unfold dist gap
  omega

theorem spread_dvd_dist (i j : Site n) : spread i j ∣ dist i j := by
  unfold dist spread
  rcases max_choice (gap i.1.val j.1.val) (gap i.2.val j.2.val) with e|e
  · rw [e]; exact Nat.gcd_dvd_left _ _
  · rw [e]; exact Nat.gcd_dvd_right _ _

theorem height_mul_spread (i j : Site n) : height i j * spread i j = dist i j :=
  Nat.div_mul_cancel (spread_dvd_dist i j)

theorem height_pos (h : i ≠ j) : 0 < height i j := by
  have hp := geo_dist_pos h
  rw [←height_mul_spread] at hp
  exact Nat.pos_of_mul_pos_right hp

theorem spread_pos (h : i ≠ j) : 0 < spread i j := by
  have hp := geo_dist_pos h
  rw [←height_mul_spread] at hp
  exact Nat.pos_of_mul_pos_left hp

theorem height_lt (i j : Site n) : height i j < n :=
  (Nat.div_le_self _ _).trans_lt (geo_dist_lt i j)

theorem spread_dvd_x (i j : Site n) : (spread i j : ℤ) ∣ (j.1.val:ℤ) - i.1.val := by
  rw [Int.ofNat_dvd_left,natAbs_gap]
  exact Nat.gcd_dvd_left _ _

theorem spread_dvd_y (i j : Site n) : (spread i j : ℤ) ∣ (j.2.val:ℤ) - i.2.val := by
  rw [Int.ofNat_dvd_left,natAbs_gap]
  exact Nat.gcd_dvd_right _ _

theorem spread_dvd_area (i j k : Site n) : spread i j ∣ (area i j k).natAbs := by
  rw [←Int.ofNat_dvd_left]
  exact dvd_sub (dvd_mul_of_dvd_left (spread_dvd_x i j) _)
    (dvd_mul_of_dvd_left (spread_dvd_y i j) _)

theorem dist_le_height_mul {B : ℕ} (hp : 0 < (area i j k).natAbs)
    (hb : (area i j k).natAbs ≤ B) : dist i j ≤ height i j * B := by
  rw [←height_mul_spread]
  exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd hp (spread_dvd_area i j k)).trans hb)

theorem height_lower {D B : ℕ} (hd : D ≤ dist i j) (hp : 0 < (area i j k).natAbs)
    (hb : (area i j k).natAbs ≤ B) : D/B ≤ height i j := by
  have e : D/B ≤ height i j * B / B := Nat.div_le_div_right (hd.trans (dist_le_height_mul hp hb))
  rwa [Nat.mul_div_cancel _ (hp.trans_le hb)] at e

def areaFiber (i j : Site n) (z : ℤ) := univ.filter fun k => area i j k = z

lemma fiber_cross (he : area i j k = area i j l) :
    gap i.1.val j.1.val * gap k.2.val l.2.val =
    gap i.2.val j.2.val * gap k.1.val l.1.val := by
  have h : ((j.1.val:ℤ)-i.1.val)*((l.2.val:ℤ)-k.2.val) =
      ((j.2.val:ℤ)-i.2.val)*((l.1.val:ℤ)-k.1.val) := by
    unfold area at he
    linarith only [he]
  simpa only [Int.natAbs_mul,natAbs_gap] using congrArg Int.natAbs h

theorem areaFiber_card (h : i ≠ j) (z : ℤ) :
    (areaFiber i j z).card ≤ (n-1) / height i j + 1 := by
  have hp := geo_dist_pos h
  unfold height dist
  unfold dist at hp
  have e : ∀ k ∈ areaFiber i j z, ∀ l ∈ areaFiber i j z, area i j k = area i j l := by
    intro k hk l hl
    exact (mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm
  rcases le_total (gap i.2.val j.2.val) (gap i.1.val j.1.val) with a|a
  · rw [max_eq_left a] at hp ⊢
    exact affine_card _ (fun x => x.1.val) (fun x => x.2.val)
      (fun _ _ hx hy => Prod.ext (Fin.ext hx) (Fin.ext hy)) (fun x => x.1.isLt) hp
      (fun k hk l hl => fiber_cross (e k hk l hl))
  · rw [max_eq_right a] at hp ⊢
    rw [Nat.gcd_comm]
    exact affine_card _ (fun x => x.2.val) (fun x => x.1.val)
      (fun _ _ hy hx => Prod.ext (Fin.ext hx) (Fin.ext hy)) (fun x => x.2.isLt) hp
      (fun k hk l hl => (fiber_cross (e k hk l hl)).symm)

theorem line_card_height (h : i ≠ j) :
    (line i j).card ≤ n / height i j + 1 :=
  (areaFiber_card h 0).trans (Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _)))

theorem line_card (h : i ≠ j) : (line i j).card ≤ n := by
  have h' : (line i j).card ≤ (n-1)/height i j + 1 := areaFiber_card h 0
  have _hn := i.1.isLt
  have h'' := Nat.div_le_self (n-1) (height i j)
  omega

def nearFiber (B : ℕ) (i j : Site n) : Finset (Site n) :=
  univ.filter fun k => 0 < (area i j k).natAbs ∧ (area i j k).natAbs ≤ B

theorem nearFiber_card (h : i ≠ j) (B : ℕ) :
    (nearFiber B i j).card ≤ 2*B*(n/height i j+1) := by
  have s : nearFiber B i j ⊆ ((offsets B).erase 0).biUnion (areaFiber i j) := by
    intro k hk
    obtain ⟨hp,hb⟩ := (mem_filter.mp hk).2
    exact mem_biUnion.mpr ⟨area i j k,mem_erase.mpr ⟨by omega,offsets_mem hb⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (card_le_card s).trans
  apply (card_biUnion_le_card_mul _ _ (n/height i j+1) _).trans
  · exact Nat.mul_le_mul_right _ (nonzero_offsets_card _)
  · intro z _
    exact (areaFiber_card h z).trans (Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _)))

end
end Heil

