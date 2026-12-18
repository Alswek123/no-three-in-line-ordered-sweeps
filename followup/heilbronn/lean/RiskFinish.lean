import Grid
import Tilt

namespace Heil.Risk
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {d : Plan (Site n)} {E : (d.End → ℝ) → ℝ}

lemma four_cover {u : ℝ} (hu : 0 ≤ u) {a b c f : Prop}
    [Decidable a] [Decidable b] [Decidable c] [Decidable f]
    (h : a ∨ b ∨ c ∨ f) :
    u ≤ ((if a then u else 0) + (if b then u else 0)) +
      ((if c then u else 0) + (if f then u else 0)) := by
  have nn (p : Prop) [Decidable p] : 0 ≤ if p then u else 0 := by split; exacts [hu,le_rfl]
  have x := nn a
  have y := nn b
  have z := nn c
  have w := nn f
  rcases h with h|h|h|h <;> rw [if_pos h] <;> linarith

lemma paid_at (P : Average d.Reach d.m zeroBook E) (v : Site n)
    (growth : E (fun z => if d.β < z.val.q d.m v then d.Z v z else 0) ≤ 1/10000)
    (near : E (fun z => if ∃ r ∈ z.val.used, z.val.hit r ∧ d.near r v
                  then d.Z v z else 0) ≤ 1/10000)
    (lines : E (fun z => if ∃ L ∈ d.tracks, v ∈ L ∧ d.cap L < z.val.total L
                  then d.Z v z else 0) ≤ 2/10000)
    (cross : E (fun z => if ∃ a b, a ≠ b ∧ d.δ < z.val.cross d a b
                  then d.Z v z else 0) ≤ 1/10000) :
    d.m * (9995/10000) ≤ E (fun z => z.val.X v) := by
  let g := fun z : d.End => if d.β < z.val.q d.m v then d.Z v z else 0
  let r := fun z : d.End => if ∃ t ∈ z.val.used, z.val.hit t ∧ d.near t v then d.Z v z else 0
  let l := fun z : d.End => if ∃ M ∈ d.tracks, v ∈ M ∧ d.cap M < z.val.total M then d.Z v z else 0
  let c := fun z : d.End => if ∃ a b, a ≠ b ∧ d.δ < z.val.cross d a b then d.Z v z else 0
  have h (z : d.End) :
      z.val.weight d.m v ∅ ≤ z.val.pay v + d.m * ((g z + r z) + (l z + c z)) := by
    have u : v ∈ z.val.used := by rw [z.property.2]; exact mem_univ _
    have pos := d.Zpos v z
    by_cases p : z.val.pay v < z.val.q d.m v
    · have ht := Plan.Reach.shortfall z.property.1 v u p
      have le : d.Z v z ≤ (g z + r z) + (l z + c z) := four_cover pos ht
      apply le_add_of_nonneg_of_le (Plan.Reach.bounds z.property.1 v u).1
      have e : z.val.weight d.m v ∅ = d.m * d.Z v z := by
        rw [Plan.Z,mul_div_cancel₀ _ d.pos.ne']
        rfl
      rw [e]
      exact mul_le_mul_of_nonneg_left le d.pos.le
    · apply le_add_of_le_of_nonneg (le_of_not_gt p)
      have nn (t : Prop) [Decidable t] : 0 ≤ if t then d.Z v z else 0 := by
        split; exacts [pos,le_rfl]
      exact mul_nonneg d.pos.le (add_nonneg (add_nonneg (nn _) (nn _)) (add_nonneg (nn _) (nn _)))
  have step := P.mono h
  rw [P.fair,P.add,P.scale,P.add,P.add,P.add] at step
  rw [P.paid]
  have bad : (E g + E r) + (E l + E c) ≤ 5/10000 := by
    exact (add_le_add (add_le_add growth near) (add_le_add lines cross)).trans (by norm_num)
  linarith only [step,mul_le_mul_of_nonneg_left bad d.pos.le]

theorem finish (P : Average d.Reach d.m zeroBook E) (hn : 0 < n)
    (hm : d.m = 1001/(1000*(n:ℝ)))
    (growth : ∀ v, E (fun z => if d.β < z.val.q d.m v then d.Z v z else 0) ≤ 1/10000)
    (near : ∀ v, E (fun z => if ∃ r ∈ z.val.used, z.val.hit r ∧ d.near r v
                  then d.Z v z else 0) ≤ 1/10000)
    (lines : ∀ v, E (fun z => if ∃ L ∈ d.tracks, v ∈ L ∧ d.cap L < z.val.total L
                  then d.Z v z else 0) ≤ 2/10000)
    (cross : ∀ v, E (fun z => if ∃ a b, a ≠ b ∧ d.δ < z.val.cross d a b
                  then d.Z v z else 0) ≤ 1/10000) :
    ∃ z : d.End, n ≤ (univ.filter (fun i => z.val.hit i)).card := by
  by_contra! hu
  have small (z : d.End) : (∑ i, z.val.X i) ≤ (n:ℝ) := by
    unfold Book.X
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (hu z).le
  have up := P.mono small
  rw [P.const,P.sum _ (fun i z => z.val.X i)] at up
  have lb := sum_le_sum (s:=univ) fun i _ => paid_at P i (growth i) (near i) (lines i) (cross i)
  rw [sum_const,nsmul_eq_mul,card_univ] at lb
  have e : (Fintype.card (Site n):ℝ) = (n:ℝ)*n := by simp [Site]
  rw [e,hm] at lb
  have h := lb.trans up
  have hp : (0:ℝ) < n := by positivity
  field_simp at h
  rw [div_le_iff₀ (by positivity)] at h
  have sq := mul_pos hp hp
  linarith

end
end Heil.Risk

