import GeoLine

namespace Heil
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
noncomputable section
variable {n : ℕ} {i j k l : Site n}

theorem geo_mem_line : k ∈ line i j ↔ area i j k = 0 := by simp [line]

theorem geo_line_start (i j : Site n) : i ∈ line i j := by
  simp [geo_mem_line, area]

theorem geo_line_end (i j : Site n) : j ∈ line i j := by
  apply geo_mem_line.mpr
  unfold area
  ring

theorem geo_line_comm (i j : Site n) : line i j = line j i := by
  ext k
  have e : area i j k = -area j i k := by unfold area; ring
  simp [geo_mem_line,e]

theorem geo_mem_swap : k ∈ line i j ↔ j ∈ line i k := by
  have e : area i j k = -area i k j := by unfold area; ring
  simp [geo_mem_line,e]

theorem geo_line_join (he : i ≠ j) (hk : k ∈ line i j) (hl : l ∈ line i j) :
    l ∈ line i k := by
  rw [geo_mem_line] at hk hl ⊢
  by_cases e : i.1.val = j.1.val
  · have hy : (j.2.val:ℤ)-i.2.val ≠ 0 := by
      intro h
      exact he (Prod.ext (Fin.ext e) (Fin.ext (by omega)))
    apply (mul_eq_zero.mp (show ((j.2.val:ℤ)-i.2.val)*area i k l = 0 from ?_)).resolve_left hy
    calc
      _ = ((k.2.val:ℤ)-i.2.val)*area i j l - ((l.2.val:ℤ)-i.2.val)*area i j k := by unfold area; ring
      _ = 0 := by rw [hk,hl]; ring
  · have hx : (j.1.val:ℤ)-i.1.val ≠ 0 := by omega
    apply (mul_eq_zero.mp (show ((j.1.val:ℤ)-i.1.val)*area i k l = 0 from ?_)).resolve_left hx
    calc
      _ = ((k.1.val:ℤ)-i.1.val)*area i j l - ((l.1.val:ℤ)-i.1.val)*area i j k := by unfold area; ring
      _ = 0 := by rw [hk,hl]; ring

theorem geo_same_line (hj : i ≠ j) (hk : i ≠ k) (h : k ∈ line i j) :
    line i j = line i k := by
  ext l
  exact ⟨geo_line_join hj h,geo_line_join hk (geo_mem_swap.mp h)⟩

theorem geo_rebase_line (hj : i ≠ j) (hk : k ∈ line i j) (hl : l ∈ line i j)
    (hne : k ≠ l) : line i j = line k l := by
  by_cases e : i = k
  · subst k
    exact geo_same_line hj hne hl
  · have t := (geo_same_line hj e hk).trans (geo_line_comm i k)
    rw [t] at hl ⊢
    exact geo_same_line (Ne.symm e) hne hl

/-- Two distinct lines have at most one grid point in common. -/
theorem geo_inter_card (hij : i ≠ j) (hkl : k ≠ l) (hne : line i j ≠ line k l) :
    (line i j ∩ line k l).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨a,b⟩ := mem_inter.mp hx
  obtain ⟨c,d⟩ := mem_inter.mp hy
  by_contra ne
  exact hne ((geo_rebase_line hij a c ne).trans (geo_rebase_line hkl b d ne).symm)

theorem geo_height_comm (i j : Site n) : height i j = height j i := by
  have e : ∀ x y, gap x y = gap y x := by intros; unfold gap; omega
  unfold height dist
  rw [e i.1.val j.1.val,e i.2.val j.2.val]

def normX (i j : Site n) := gap i.1.val j.1.val / spread i j
def normY (i j : Site n) := gap i.2.val j.2.val / spread i j

theorem normX_mul (i j : Site n) : normX i j * spread i j = gap i.1.val j.1.val :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem normY_mul (i j : Site n) : normY i j * spread i j = gap i.2.val j.2.val :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

theorem normXY_max (i j : Site n) : max (normX i j) (normY i j) = height i j := by
  unfold normX normY height dist spread
  rcases le_total (gap i.1.val j.1.val) (gap i.2.val j.2.val) with h|h
  · rw [max_eq_right h,max_eq_right (Nat.div_le_div_right h)]
  · rw [max_eq_left h,max_eq_left (Nat.div_le_div_right h)]

theorem geo_height_le (hj : i ≠ j) (hk : i ≠ k) (h : k ∈ line i j) :
    height i j ≤ height i k := by
  have c := fiber_cross ((geo_mem_line.mp (geo_line_start i j)).trans (geo_mem_line.mp h).symm)
  rw [←normY_mul i k,←normX_mul i k,←mul_assoc,←mul_assoc] at c
  have e := Nat.eq_of_mul_eq_mul_right (spread_pos hk) c
  have hp := height_pos hk
  rw [←normXY_max] at hp ⊢
  rw [←normXY_max i k]
  have hd := geo_dist_pos hj
  unfold dist at hd
  rcases le_total (gap i.1.val j.1.val) (gap i.2.val j.2.val) with a|a
  · rw [max_eq_right a] at hd
    have hy : 0 < normY i k := by
      by_contra hz
      rw [Nat.eq_zero_of_le_zero (le_of_not_gt hz),mul_zero] at e
      have := (mul_eq_zero.mp e.symm).resolve_left hd.ne'
      omega
    have eb := gcd_separation hd e.symm hy
    rw [Nat.gcd_comm] at eb
    unfold normY normX spread
    exact max_le (le_trans (Nat.div_le_div_right a) (eb.trans (le_max_right _ _)))
      (eb.trans (le_max_right _ _))
  · rw [max_eq_left a] at hd
    have hx : 0 < normX i k := by
      by_contra hz
      rw [Nat.eq_zero_of_le_zero (le_of_not_gt hz),mul_zero] at e
      have := (mul_eq_zero.mp e).resolve_left hd.ne'
      omega
    have eb := gcd_separation hd e hx
    unfold normY normX spread
    exact max_le (eb.trans (le_max_left _ _))
      (le_trans (Nat.div_le_div_right a) (eb.trans (le_max_left _ _)))

theorem geo_height_eq (hj : i ≠ j) (hk : i ≠ k) (h : k ∈ line i j) :
    height i j = height i k :=
  le_antisymm (geo_height_le hj hk h) (geo_height_le hk hj (geo_mem_swap.mp h))

end
end Heil

