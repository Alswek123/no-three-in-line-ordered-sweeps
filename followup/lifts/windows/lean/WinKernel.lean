import WinMom

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Quadratic positivity for the entire truncated character matrix.
The proof writes the form as a sum of row squares divided by block sizes. -/
variable {I : Type*}

theorem sum_divR (t : Finset I) (g : I → ℝ) (x : ℝ) :
    (∑ i ∈ t, g i) / x = ∑ i ∈ t, g i / x := by
  simp only [div_eq_mul_inv, sum_mul]

theorem block_psd (T : Finset I) (K : I → I → ℝ)
    (normK : ∀ i ∈ T, K i i = 1) (sym : ∀ i j, K i j = K j i)
    (link : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, K i j ≠ 0 → K j k ≠ 0 →
       K i k = K i j * K j k) (c : I → ℝ) :
    0 ≤ ∑ i ∈ T, (∑ j ∈ T, c i * c j * K i j) := by
  let F : I → ℝ := fun i => ∑ j ∈ T, c j * K i j
  let r : I → ℝ := fun i => ∑ j ∈ T, if K i j ≠ 0 then (1 : ℝ) else 0
  have rp : ∀ i ∈ T, 0 < r i := by
    intro i hi
    apply sum_pos'
    · intro j _
      split <;> norm_num
    · refine ⟨i,hi,?_⟩
      simp [normK _ hi]
  have row : ∀ i ∈ T, ∀ j ∈ T, K i j ≠ 0 →
      r i = r j ∧ F i = K i j * F j := by
    intro i hi j hj hn
    have hp : K j i ≠ 0 := by rw [sym]; exact hn
    have hmem : ∀ k ∈ T, K i k ≠ 0 ↔ K j k ≠ 0 := by
      intro k hk
      constructor
      · intro hn'
        rw [link _ hj _ hi _ hk hp hn']
        exact mul_ne_zero hp hn'
      · intro hn'
        rw [link _ hi _ hj _ hk hn hn']
        exact mul_ne_zero hn hn'
    constructor
    · apply sum_congr rfl
      intro k hk
      simp only [hmem k hk]
    · unfold F
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      by_cases h : K j k = 0
      · have hu : K i k = 0 := by
          by_contra hh
          exact (hmem k hk).mp hh h
        rw [hu, h]
        ring
      · rw [link _ hi _ hj _ hk hn h]
        ring
  let f : I → I → ℝ := fun i j =>
    (if K i j ≠ 0 then (1 : ℝ) else 0) * (c i * F i) / r i
  have rr : ∀ i ∈ T, (∑ j ∈ T, c i * c j * K i j) = ∑ j ∈ T, f i j := by
    intro i hi
    unfold f
    rw [← sum_divR, ← sum_mul]
    change _ = r i * (c i * F i) / r i
    rw [mul_div_cancel_left₀ _ (rp i hi).ne']
    unfold F
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [sum_congr rfl rr, sum_comm]
  apply sum_nonneg
  intro j hj
  have hb : (∑ i ∈ T, f i j) = F j ^ 2 / r j := by
    calc
      _ = ∑ i ∈ T, (c i * K j i) * F j / r j := by
        apply sum_congr rfl
        intro i hi
        unfold f
        by_cases he : K i j = 0
        · simp [he, sym j i]
        · obtain ⟨hr,hf⟩ := row i hi j hj he
          rw [if_pos he, one_mul, hr, hf, sym i j, mul_assoc]
      _ = _ := by rw [← sum_divR, ← sum_mul, pow_two]
  rw [hb]
  exact div_nonneg (sq_nonneg _) (rp _ hj).le

variable {E V : Type*} [DecidableEq V] {D : ℕ} {A : E → Finset V} {s : E → ℝ}

theorem psd (h : Expands A D) (hs : ∀ i, s i * s i = 1)
    (T : Finset I) (X : I → Finset V) (hx : ∀ i ∈ T, (X i).card ≤ D)
    (c : I → ℝ) :
    0 ≤ ∑ i ∈ T, (∑ j ∈ T, c i * c j * mom A D s (X i ∆ X j)) := by
  refine block_psd T (fun i j => mom A D s (X i ∆ X j)) ?_ ?_ ?_ c
  · intro i _
    dsimp only
    rw [symmDiff_eq_empty.mpr rfl, norm s h]
  · intro i j
    dsimp only
    rw [symmDiff_comm]
  · intro i hi j _ k hk ij jk
    exact block h hs _ _ _ (hx _ hi) (hx _ hk) ij jk

end Bundles
end Reveal
