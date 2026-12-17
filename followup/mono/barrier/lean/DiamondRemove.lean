import DiamondDepend

open Finset
noncomputable section
namespace Reveal
namespace Diamond

namespace Depend.Model
variable {E Ω : Type} [DecidableEq E] [Fintype Ω]
variable (D : Model E Ω)

theorem prod_loss {A B : Finset E} (h : B ⊆ A) (w : Ω) :
    D.prodF B w - D.t*(∑ i ∈ A \ B, D.x i w * D.prodF B w) ≤ D.prodF A w := by
  have H := mul_le_mul_of_nonneg_right (D.product_linear (A \ B) w) (D.prod_pos B w)
  unfold prodF at *
  rw [prod_sdiff h] at H
  rw [← sum_mul]
  linarith

theorem z_loss {A B : Finset E} (h : B ⊆ A) :
    D.Z B - D.t*(∑ i ∈ A \ B, D.hit i B) ≤ D.Z A := by
  unfold Z hit expct
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro w _
  have H := mul_le_mul_of_nonneg_left (D.prod_loss h w) (D.pn w)
  rw [← mul_sum]
  linarith

theorem event_loss {A B : Finset E} (h : B ⊆ A) (i : E) :
    D.hit i B - D.t*(∑ j ∈ A \ B, D.both i j B) ≤ D.hit i A := by
  unfold hit both expct
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro w _
  have H := mul_le_mul_of_nonneg_left (D.prod_loss h w)
    (mul_nonneg (D.pn w) (D.xn i w))
  simp_rw [mul_assoc (D.x i w),← mul_sum]
  linarith

theorem remove (hg : D.Good) (A : Finset E) (i : E) :
    D.Z (A \ D.nbr i) ≤ 2*D.Z A := by
  induction A using Finset.strongInductionOn generalizing i with
  | _ A ih =>
    let B := A \ D.nbr i
    have hb : B ⊆ A := sdiff_subset
    by_cases he : B = A
    · change D.Z B ≤ 2*D.Z A
      rw [he]
      linarith [D.z_pos A]
    have hs : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hb,he⟩
    have h₁ (j : E) : D.hit j B ≤ D.μ j * (2*D.Z B) := by
      apply (D.hit_anti j (show B \ D.nbr j ⊆ B from sdiff_subset)).trans
      rw [hg.one j _ sdiff_disjoint]
      exact mul_le_mul_of_nonneg_left (ih B hs j) (D.μ_pos j)
    have h₂ : A \ B ⊆ D.nbr i := by
      intro j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      exact by_contra fun no => hn (mem_sdiff.mpr ⟨hj,no⟩)
    have h₃ : (∑ j ∈ A \ B, D.hit j B) ≤ D.budget (D.nbr i)*(2*D.Z B) := by
      apply (sum_le_sum (s:=A \ B) (fun j _ => h₁ j)).trans
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (D.budget_mono h₂)
        (mul_nonneg (by norm_num) (D.z_pos _))
    have h₄ := mul_le_mul_of_nonneg_left h₃ D.tn
    have h₅ := mul_le_mul_of_nonneg_right (hg.cap i) (D.z_pos B)
    change D.Z B ≤ 2*D.Z A
    linarith only [D.z_loss hb,h₄,h₅]

def costs (i : E) : ℝ := ∑ j ∈ (D.nbr i).erase i, D.pair i j

/-- The mean loss in one more factor is bounded by an overlap sum. -/
theorem compare_hit (hg : D.Good) (A : Finset E) (i : E) (ha : i ∉ A) :
    (D.μ i - 4*D.t*D.costs i)*D.Z A ≤ D.hit i A := by
  let B := A \ D.nbr i
  have hb : B ⊆ A := sdiff_subset
  have hi : Disjoint B (D.nbr i) := sdiff_disjoint
  have h₁ (j : E) : D.both i j B ≤ D.pair i j * (4*D.Z A) := by
    have hB : B \ D.nbr j ⊆ B := sdiff_subset
    apply (D.both_anti i j hB).trans
    rw [hg.two i j _ (Disjoint.mono_left hB hi) sdiff_disjoint]
    apply mul_le_mul_of_nonneg_left _ (D.pair_pos i j)
    have h : D.Z B ≤ 2*D.Z A := D.remove hg A i
    linarith [D.remove hg B j]
  have h₂ : A \ B ⊆ (D.nbr i).erase i := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    apply mem_erase.mpr
    exact ⟨fun e => ha (e ▸ hj), by_contra fun no => hn (mem_sdiff.mpr ⟨hj,no⟩)⟩
  have h₃ : (∑ j ∈ A \ B, D.both i j B) ≤ D.costs i*(4*D.Z A) := by
    apply (sum_le_sum (s:=A \ B) (fun j _ => h₁ j)).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg h₂ (fun j _ _ => D.pair_pos i j))
      (mul_nonneg (by norm_num) (D.z_pos A))
  have h₄ := D.event_loss hb i
  rw [hg.one i _ hi] at h₄
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ D.tn,
    mul_le_mul_of_nonneg_left (D.z_anti hb) (D.μ_pos i)]

end Depend.Model

end Diamond
end Reveal
