import DiamondTail

open Finset
noncomputable section
namespace Reveal
namespace Diamond

namespace Depend.Model
variable {E Ω : Type} [DecidableEq E] [Fintype Ω]
variable (D : Model E Ω)

open Real

theorem short_removal (hg : D.Good) (A : Finset E) (i : E) {η : ℝ}
    (c : D.t*D.budget (D.nbr i) ≤ η) :
    D.Z (A \ D.nbr i) ≤ (1+4*η)*D.Z A := by
  let B := A \ D.nbr i
  have hb : B ⊆ A := sdiff_subset
  have h₁ (j : E) : D.hit j B ≤ D.μ j * (4*D.Z A) := by
    apply (D.hit_anti j (show B \ D.nbr j ⊆ B from sdiff_subset)).trans
    rw [hg.one j _ sdiff_disjoint]
    apply mul_le_mul_of_nonneg_left _ (D.μ_pos j)
    have h : D.Z B ≤ 2*D.Z A := D.remove hg A i
    linarith [D.remove hg B j]
  have h₂ : A \ B ⊆ D.nbr i := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    exact by_contra fun no => hn (mem_sdiff.mpr ⟨hj,no⟩)
  have h₃ : (∑ j ∈ A \ B, D.hit j B) ≤ D.budget (D.nbr i)*(4*D.Z A) := by
    apply (sum_le_sum (s:=A \ B) (fun j _ => h₁ j)).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (D.budget_mono h₂)
      (mul_nonneg (by norm_num) (D.z_pos _))
  change D.Z B ≤ (1+4*η)*D.Z A
  linarith only [D.z_loss hb,mul_le_mul_of_nonneg_left h₃ D.tn,
      mul_le_mul_of_nonneg_right c (D.z_pos A)]

theorem small_event {a η : ℝ} (ha : 0 ≤ a) (h : a ≤ η) (he : η ≤ 1/8) :
    exp (-((1+10*η)*a)) ≤ 1-(1+4*η)*a := by
  have hn := ha.trans h
  have h₀ : (1+4*η)*a ≤ 2*a :=
    mul_le_mul_of_nonneg_right (by linarith) ha
  have h₁ : 0 ≤ 1-(1+4*η)*a := by linarith
  have h₂ : (1+10*η) ≤ 3 := by linarith
  have h₃ := mul_le_mul h₀ h₂ (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (add_one_le_exp ((1+10*η)*a)) h₁
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h₅ : (1+4*η)*a*(1+10*η) ≤ 6*η := by linarith
  linarith only [h₄,mul_le_mul_of_nonneg_right h₅ ha]

theorem lower (hg : D.Good) (A : Finset E) {η : ℝ}
    (he : η ≤ 1/8) (h : ∀ i, D.t*D.μ i ≤ η)
    (c : ∀ i, D.t*D.budget (D.nbr i) ≤ η) :
    exp (-(1+10*η)*D.t*D.budget A) ≤ D.Z A := by
  induction A using Finset.induction_on with
  | empty => simp [Z,expct,prodF,budget,D.total]
  | @insert i a hi ih =>
    have h₁ : D.hit i a ≤ D.μ i*((1+4*η)*D.Z a) := by
      apply (D.hit_anti i (show a \ D.nbr i ⊆ a from sdiff_subset)).trans
      rw [hg.one _ _ sdiff_disjoint]
      exact mul_le_mul_of_nonneg_left (D.short_removal hg _ _ (c i)) (D.μ_pos i)
    have h₂ := mul_le_mul_of_nonneg_left h₁ D.tn
    have h₃ := small_event (mul_nonneg D.tn (D.μ_pos i)) (h i) he
    have h₄ := mul_le_mul_of_nonneg_right h₃ (D.z_pos a)
    have h₅ := mul_le_mul_of_nonneg_left ih (exp_pos (-((1+10*η)*(D.t*D.μ i)))).le
    rw [← exp_add] at h₅
    rw [D.split hi,show D.budget (insert i a) = D.μ i + D.budget a from sum_insert hi]
    convert h₅.trans (h₄.trans (show (1-(1+4*η)*(D.t*D.μ i))*D.Z a ≤
      D.Z a-D.t*D.hit i a by linarith only [h₂])) using 2
    ring

end Depend.Model

end Diamond
end Reveal
