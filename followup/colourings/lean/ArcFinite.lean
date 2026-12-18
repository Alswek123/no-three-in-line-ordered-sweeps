import ArcLayers

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {n : ℕ}

lemma layer_range (v : Site n) {a : ℕ} (ha : a ≤ v.1.val) :
    0 ≤ layerMass v a ∧ layerMass v a ≤ 2/(n:ℝ) := by
  have np : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  obtain ⟨lo,hi⟩ := point_range v
  have sl : (a:ℝ)/n ≤ point v :=
    (div_le_div_of_nonneg_right (by exact_mod_cast ha) (by positivity)).trans lo
  have sz : 0 ≤ (a:ℝ)/n := by positivity
  obtain ⟨p,q⟩ := hand_range (sub_nonneg.mpr sl) (show point v - a/n ≤ 1 by linarith)
  unfold layerMass
  exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

lemma vertical_bound (v : Site n) : lineTerm v 0 0 ≤ 4 := by
  have np : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  obtain ⟨p,q⟩ := layer_range v (Nat.zero_le _)
  have r : ((layer v 0 0).card:ℝ) ≤ (n:ℝ)*n := by exact_mod_cast vertical_card v
  unfold lineTerm
  apply (mul_le_mul r (mul_self_le_mul_self p q) (mul_self_nonneg _) (by positivity)).trans
  apply le_of_eq
  field_simp
  ring

lemma term_bound (v : Site n) {a b : ℕ} (ha : a ∈ Icc 1 v.1.val) (hb : b ∈ Ico 1 a) :
    lineTerm v a b ≤ 4/(n:ℝ)^2 +
    (2001/2000:ℝ)^2 * (gapKernel (point v) n a b * (Nat.gcd a b:ℝ)) := by
  have np : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  obtain ⟨ap,ax⟩ := mem_Icc.mp ha
  obtain ⟨pa,qa⟩ := layer_range v ax
  obtain ⟨pb,qb⟩ := layer_range v ((mem_Ico.mp hb).2.le.trans ax)
  have c : ((layer v a b).card:ℝ) ≤ 1 + (n:ℝ)*a.gcd b/a :=
    le_trans (by exact_mod_cast layer_card v a b) (choices_real n v.2.val b ap)
  unfold lineTerm
  apply (mul_le_mul_of_nonneg_right c (mul_nonneg pa pb)).trans
  rw [add_mul,one_mul]
  apply add_le_add
  · exact (mul_le_mul qa qb pb (by positivity)).trans (by apply le_of_eq; ring)
  · apply le_of_eq
    unfold gapKernel layerMass hand
    field_simp
    ring

lemma error_sum (v : Site n) : triSum v.1.val (fun _ _ => 4/(n:ℝ)^2) ≤ 4 := by
  have np : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  have each : ∀ a ∈ Icc 1 v.1.val, (∑ _ ∈ Ico 1 a, 4/(n:ℝ)^2) ≤ (n:ℝ)*(4/n^2) := by
    intro a ha
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have q : (Ico 1 a).card ≤ n := by
      rw [Nat.card_Ico]
      have t := (mem_Icc.mp ha).2
      omega
    exact_mod_cast q
  have s := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at s
  apply s.trans
  have t : (v.1.val:ℝ) ≤ n := by exact_mod_cast v.1.isLt.le
  apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (n:ℝ)*(4/n^2))).trans
  apply le_of_eq
  field_simp
  ring

theorem risk_cap (v : Site n) :
    risk v ≤ 999/1000 * (Real.log n + (1+Real.log 200)) + 21 := by
  have np : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  have s := sum_le_sum (s := Icc 1 v.1.val) fun a ha => sum_le_sum (s := Ico 1 a) fun b hb => term_bound v (a:=a) (b:=b) ha hb
  simp_rw [sum_add_distrib,←mul_sum] at s
  have r := gap_cap (by unfold point; positivity) (point_range v).2 np
    v.1.isLt.le (point_range v).1
  have y := error_sum v
  rw [risk_layers]
  unfold gapRisk triSum at r
  unfold triSum at y ⊢
  linarith only [s,r,y,vertical_bound v]

end
end ArcColour
