import RiskVolume
import GeoDual

namespace Heil.Risk
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n B H R K L : ℕ} {S : Finset (Site n)} {v w i : Site n} {m : ℝ}

lemma vol_pair (hm : 0 ≤ m) (hn : m*n ≤ 2) (hs : S.card ≤ K*3)
    (hvi : v ≠ i) (hwi : w ≠ i) :
    vol B H R m S v i * vol B H R m S w i ≤
      vCap B H K ^ 2 * (pCharge S v i * pCharge S w i +
        (if i ∈ bonus B R S v ∪ bonus B R S w then 1 else 0)) := by

  have hw := vol_nonneg (B:=B) (H:=H) (R:=R) hm S w i
  have cap := (vCap_pos B H K).le
  rw [sq]
  split
  · apply (mul_le_mul (vol_le hm hn hs hvi) (vol_le hm hn hs hwi) hw cap).trans
    exact le_mul_of_one_le_right (mul_nonneg cap cap)
      (le_add_of_nonneg_left (mul_nonneg (pCharge_nonneg _ _ _) (pCharge_nonneg _ _ _)))
  · rename_i h
    rw [add_zero,mul_mul_mul_comm]
    apply mul_le_mul (vol_charge hm hn hs hvi _) (vol_charge hm hn hs hwi _) hw
      (mul_nonneg cap (pCharge_nonneg _ _ _))
    · exact fun b => h (mem_union.mpr (Or.inl b))
    · exact fun b => h (mem_union.mpr (Or.inr b))

lemma bonus_real (B : ℕ) (v : Site n) (hr : 0 < R) (hs : S.card ≤ K*3) :
    ((bonus B R S v).card:ℝ) ≤ (K*3)*(2*B)*(n/(R:ℝ)+1) := by
  have h : ((bonus B R S v).card:ℝ) ≤ (K*3:ℝ) * (2*B*(((n/R:ℕ):ℝ)+1)) := by
    exact_mod_cast ((bonus_card B hr S v).trans (Nat.mul_le_mul_right _ hs))
  apply h.trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast Nat.div_mul_le_self n R

theorem vol_dual (hm : 0 ≤ m) (hn : m*n ≤ 2) (hs : S.card ≤ K*3) (hvw : v ≠ w)
    (hr : 0 < R) (hl : 0 < L) :
    (∑ i ∈ univ \ line v w, vol B H R m S v i * vol B H R m S w i) ≤
    vCap B H K ^ 2 * ((((2*(L:ℝ)+1)^2+K*3)^2 + 2*((K*3:ℝ)*n+24*n*(1+Real.log n))/L)
      + 2*(K*3)*(2*B)*(n/(R:ℝ)+1)) := by
  have each (i) (h : i ∈ univ \ line v w) :
      vol B H R m S v i * vol B H R m S w i ≤
      vCap B H K ^ 2 * (pCharge S v i * pCharge S w i +
        (if i ∈ bonus B R S v ∪ bonus B R S w then 1 else 0)) := by
    have he := (mem_sdiff.mp h).2
    have a : v ≠ i := by rintro rfl; exact he (geo_line_start _ _)
    have b : w ≠ i := by rintro rfl; exact he (geo_line_end _ _)
    exact vol_pair hm hn hs a b
  apply (sum_le_sum each).trans
  rw [←mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add
  · apply (pCharge_dual S hvw hl).trans
    push_cast
    have h : (S.card:ℝ) ≤ K*3 := by exact_mod_cast hs
    gcongr
  · rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    let T := bonus B R S v ∪ bonus B R S w
    have sub : ((univ \ line v w).filter fun i => i ∈ T) ⊆ T := fun _ h => (mem_filter.mp h).2
    have u := (card_le_card sub).trans (card_union_le _ _)
    apply (Nat.cast_le (α:=ℝ) |>.mpr u).trans
    rw [Nat.cast_add]
    linarith only [bonus_real B v hr hs,bonus_real B w hr hs]

end
end Heil.Risk


