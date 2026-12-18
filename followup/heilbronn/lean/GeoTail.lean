import GeoPencil
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

namespace Heil
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
noncomputable section
variable {n H h : ℕ} {i j : Site n} {L : Finset (Site n)}

def highPencil (i : Site n) (H : ℕ) := (Icc (H+1) n).biUnion (pencil i)

theorem highPencil_mem : L ∈ highPencil i H ↔ ∃ j, i ≠ j ∧ H < height i j ∧ line i j = L := by
  constructor
  · intro hL
    obtain ⟨d,hd,ht⟩ := mem_biUnion.mp hL
    obtain ⟨j,hij,rfl,rfl⟩ := pencil_mem.mp ht
    exact ⟨j,hij,(mem_Icc.mp hd).1,rfl⟩
  · rintro ⟨j,hij,hH,rfl⟩
    exact mem_biUnion.mpr ⟨height i j,mem_Icc.mpr ⟨hH,(height_lt i j).le⟩,pencil_line hij⟩

theorem geo_pencil_disjoint (i : Site n) (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) (pencil i) := by
  intro a _ b _ hab
  apply disjoint_left.mpr
  intro L ha hb
  obtain ⟨j,hij,rfl,rfl⟩ := pencil_mem.mp ha
  obtain ⟨k,hik,rfl,hk⟩ := pencil_mem.mp hb
  exact hab (geo_height_eq hij hik (by rw [←hk]; exact geo_line_end i k))

theorem geo_line_multiply (hij : i ≠ j) :
    (line i j).card * height i j ≤ 2*n := by
  apply (Nat.mul_le_mul_right _ (line_card_height hij)).trans
  rw [add_mul,one_mul]
  have := Nat.div_mul_le_self n (height i j)
  have := height_lt i j
  omega

theorem geo_line_fraction (hij : i ≠ j) :
    ((line i j).card:ℝ) / n ≤ 2 / (height i j:ℝ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.1.isLt
  have hp := height_pos hij
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast geo_line_multiply hij

theorem pencil_card_linear (i : Site n) (hp : 0 < h) : (pencil i h).card ≤ 12*h := by
  have := pencil_card i h
  omega

theorem pencil_cube (i : Site n) (hp : 0 < h) :
    (∑ L ∈ pencil i h, ((L.card:ℝ)/n)^3) ≤ 96*(1/(h:ℝ)^2) := by
  calc
    _ ≤ ∑ _L ∈ pencil i h, (2/(h:ℝ))^3 := by
      apply sum_le_sum
      intro L hL
      obtain ⟨j,hij,rfl,rfl⟩ := pencil_mem.mp hL
      exact pow_le_pow_left₀ (by positivity) (geo_line_fraction hij) _
    _ = ((pencil i h).card:ℝ) * (2/(h:ℝ))^3 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 12 * (h:ℝ) * (2/(h:ℝ))^3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast pencil_card_linear i hp) (by positivity)
    _ = _ := by field_simp; ring

theorem geo_recip_tail (hH : 0 < H) (n : ℕ) :
    (∑ d ∈ Icc (H+1) n, 1/(d:ℝ)^2) ≤ 1/(H:ℝ) := by
  by_cases e : n < H
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty]
    positivity
  have aux : ∀ m : ℕ, H ≤ m →
      (∑ d ∈ Icc (H+1) m, 1/(d:ℝ)^2) + 1/(m:ℝ) ≤ 1/(H:ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have p : 0 < m := hH.trans_le hm
      rw [sum_Icc_succ_top (by omega),add_assoc]
      apply le_trans _ ih
      apply add_le_add le_rfl
      rw [Nat.cast_succ]
      have pm : 0 < (m:ℝ) := by exact_mod_cast p
      field_simp [pm.ne']
      apply (div_le_div_iff₀ (by positivity) pm).mpr
      nlinarith
  exact (le_add_of_nonneg_right (by positivity)).trans (aux n (le_of_not_gt e))

theorem highPencil_cube (i : Site n) (hH : 0 < H) :
    (∑ L ∈ highPencil i H, ((L.card:ℝ)/n)^3) ≤ 96/(H:ℝ) := by
  rw [highPencil,sum_biUnion (geo_pencil_disjoint i _)]
  have a : ∀ h ∈ Icc (H+1) n, 0 < h := fun _ h => lt_of_lt_of_le (by omega) (mem_Icc.mp h).1
  apply (sum_le_sum (fun h hh => pencil_cube i (a h hh))).trans
  rw [←mul_sum,show (96:ℝ)/(H:ℝ) = 96*(1/H) by ring]
  exact mul_le_mul_of_nonneg_left (geo_recip_tail hH n) (by norm_num)

theorem highPencil_four (i : Site n) (hH : 0 < H) :
    (∑ L ∈ highPencil i H, ((L.card:ℝ)/n)^4) ≤ 96/(H:ℝ) := by
  apply le_trans _ (highPencil_cube i hH)
  apply sum_le_sum
  intro L hL
  obtain ⟨j,hij,_,rfl⟩ := highPencil_mem.mp hL
  have pn : 0 < n := Nat.zero_lt_of_lt i.1.isLt
  have u : ((line i j).card:ℝ)/n ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast line_card hij)
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) u
end
end Heil


