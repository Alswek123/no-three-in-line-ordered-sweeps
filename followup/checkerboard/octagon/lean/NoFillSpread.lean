import NoFillBlock

namespace NoFill
open Finset
noncomputable section

theorem rearrange (J K : Finset ℤ) (q P : ℤ → ℝ)
    (cap : ∀ j ∈ J, 0 ≤ q j ∧ q j ≤ 1)
    (inside : ∀ j ∈ K, P j ≤ 0) (outside : ∀ j ∉ K, 0 ≤ P j) :
    ∑ j ∈ K, P j ≤ ∑ j ∈ J, q j * P j := by
  have h : ∑ j ∈ J ∩ K, -P j ≤ ∑ j ∈ K, -P j := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    exact fun j hj _ => neg_nonneg.mpr (inside j hj)
  rw [sum_neg_distrib,sum_neg_distrib,neg_le_neg_iff] at h
  refine h.trans (le_trans (b := ∑ j ∈ J ∩ K, q j * P j) ?_ ?_)
  · apply sum_le_sum
    intro j hj
    obtain ⟨s,t⟩ := mem_inter.mp hj
    simpa only [one_mul] using mul_le_mul_of_nonpos_right (cap j s).2 (inside j t)
  apply sum_le_sum_of_subset_of_nonneg inter_subset_left
  intro j hj a
  exact mul_nonneg (cap j hj).1 (outside j fun b => a (mem_inter.mpr ⟨hj,b⟩))

def P (w : ℕ) (x : ℝ) (i : ℤ) : ℝ := ((i:ℝ)+ -x)^2-((w:ℝ)/2)^2

theorem line_minimal (J : Finset ℤ) (q : ℤ → ℝ)
    (cap : ∀ j ∈ J, 0 ≤ q j ∧ q j ≤ 1) (w : ℕ) (x : ℝ) :
    (w:ℝ)*(((w:ℝ)^2-1)/12-((w:ℝ)/2)^2) ≤ ∑ j ∈ J, q j * P w x j := by
  let l : ℤ := ⌈x-(w:ℝ)/2⌉
  have s : x-(w:ℝ)/2 ≤ (l:ℝ) := Int.le_ceil _
  have t : (l:ℝ) < x-(w:ℝ)/2+1 := Int.ceil_lt_add_one _
  refine le_trans (b := ∑ i ∈ block l w, P w x i) ?_ (rearrange _ _ _ _ cap ?_ ?_)
  · unfold P
    rw [sum_sub_distrib,block_sq,sum_const,block_card,nsmul_eq_mul]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (sq_nonneg (midpoint l w + -x))]
  · intro i hi
    rw [in_block] at hi
    have lo : (l:ℝ) ≤ i := by exact_mod_cast hi.1
    have up : (i:ℝ)+1 ≤ l+(w:ℝ) := by
      exact_mod_cast (show i+1 ≤ l+w by omega)
    unfold P
    apply sub_nonpos.mpr
    have a : 0 ≤ (w:ℝ)/2-((i:ℝ)+ -x) := by linarith only [t,up]
    have b : 0 ≤ (w:ℝ)/2+((i:ℝ)+ -x) := by linarith only [s,lo]
    linarith only [mul_nonneg a b]
  intro i hi
  rw [in_block] at hi
  unfold P
  apply sub_nonneg.mpr
  rcases (show i+1 ≤ l ∨ l+w ≤ i by omega) with h|h
  · have a : (i:ℝ)+1 ≤ l := by exact_mod_cast h
    have u : (w:ℝ)/2 ≤ -((i:ℝ)+ -x) := by linarith only [t,a]
    exact (pow_le_pow_left₀ (by positivity) u 2).trans_eq (neg_sq _)
  have a : (l:ℝ)+(w:ℝ) ≤ i := by exact_mod_cast h
  exact pow_le_pow_left₀ (by positivity) (by linarith only [s,a]) _

structure Distribution (J : Finset ℤ) (q : ℤ → ℝ) (w : ℕ) (c d : ℝ) : Prop where
  cap : ∀ i ∈ J, 0 ≤ q i ∧ q i ≤ 1
  total : ∑ i ∈ J, q i=(w:ℝ)
  first : ∑ i ∈ J, q i * i=c
  second : ∑ i ∈ J, q i * (i:ℝ)^2=d

theorem variance {J : Finset ℤ} {q : ℤ → ℝ} {w : ℕ} {c d : ℝ}
    (h : Distribution J q w c d) (hw : 0 < w) : spread w c d ≤ 0 := by
  have hp : 0 < (w:ℝ) := by positivity
  let x := c/(w:ℝ)
  have e : x*w=c := div_mul_cancel₀ c hp.ne'
  have a := line_minimal J q h.cap w x
  have b (i : ℤ) : q i * P w x i=q i*(i:ℝ)^2-2*x*(q i*i)+(x^2-((w:ℝ)/2)^2)*q i := by
    unfold P
    ring
  simp only [b,sum_add_distrib,sum_sub_distrib,←mul_sum,h.total,h.first,h.second] at a
  unfold spread
  rw [←e] at a ⊢
  linarith only [mul_le_mul_of_nonneg_left a hp.le]

end
end NoFill
