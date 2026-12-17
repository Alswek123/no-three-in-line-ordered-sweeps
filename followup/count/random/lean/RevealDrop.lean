import Blocked

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Numerical conditions on an incidence system at side length n. -/
structure Scale (V : Type) [Fintype V] (n : ℕ) (S t W : ℝ) : Prop where
  side : 100 ≤ n
  large : 5500 ≤ Real.log n
  size : Fintype.card V = n * n
  threshold : -Real.log t ≤ 7/4 * Real.log n
  density : Real.log n ≤ 260 * (n:ℝ)^2 * S
  damping : 16*(n:ℝ)*W ≤ 1

variable {n j : ℕ} {S t W : ℝ} {F : Family V} {p : V → ℝ}

omit [DecidableEq V] in
theorem Scale.base (s : Scale V n S t W) :
    0 < ((n:ℝ)^2)⁻¹ ∧ (Fintype.card V : ℝ) * ((n:ℝ)^2)⁻¹ = 1 ∧
    Real.log (((n:ℝ)^2)⁻¹) = -2 * Real.log n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := s.side; omega)
  refine ⟨by positivity, ?_, ?_⟩
  · rw [s.size,Nat.cast_mul,← sq]
    exact mul_inv_cancel₀ (by positivity)
  · rw [Real.log_inv,Real.log_pow]
    norm_num

omit [DecidableEq V] in
theorem Scale.light_bound (s : Scale V n S t W) (ht : 0 < t)
    (hp : ∀ x, 0 ≤ p x) (hu : ∑ x, p x = 1) :
    entropy p ≤ 7/4*Real.log n + 1 + (Real.log n/4) * smallMass p t := by
  obtain ⟨hd,he,hl⟩ := s.base
  have e := entropy_le_two hp hu hd ht
  rw [he,hl] at e
  have q : smallMass p t ≤ 1 := (sum_le_sum_of_subset_of_nonneg
    (f := p) (subset_univ (light p t)) (fun x _ _ => hp x)).trans hu.le
  linarith only [e, mul_nonneg (sub_nonneg.mpr s.threshold) (sub_nonneg.mpr q)]

theorem Scale.first (s : Scale V n S t W) (F : Family V) (hj : j < F.m) :
    F.avgH j ≤ 2 * Real.log n := by
  rw [Family.avgH,← F.expect_const hj.le (2*Real.log n)]
  refine F.expect_mono j fun A ha => ?_
  obtain ⟨hd,he,hl⟩ := s.base
  have e := entropy_le_one (F.nn A) (F.norm ha hj) hd
  rw [he,hl] at e
  unfold Family.localH
  linarith

theorem Scale.many (s : Scale V n S t W) (ht : 0 < t) (hj : j < F.m)
    (hi : 2*Real.log n - Real.log n/64 ≤ F.avgH j) :
    7/8 ≤ F.expect j (fun A => smallMass (F.prob A) t) := by
  have hc := F.expect_mono j (f := F.localH)
    (g := fun A => 7/4*Real.log n + 1 + (Real.log n/4) * smallMass (F.prob A) t)
    fun A ha => s.light_bound ht (F.nn A) (F.norm ha hj)
  rw [F.expect_add,F.expect_const hj.le,F.expect_scale] at hc
  unfold Family.avgH at hi
  by_contra! hh
  linarith only [hc, hi, s.large, mul_le_mul_of_nonneg_left hh.le
    (show 0 ≤ Real.log n by linarith [s.large])]

variable {I : Type} {L : Atlas V I} {w : I → ℝ}

theorem Atlas.Weights.gain (hw : L.Weights w S t W) (hj : j+1 < F.m) :
    S * F.expect j (fun A => smallMass (F.prob A) t) - S/2 ≤
      2 * F.expect j (F.recent (L.exposure F)) + 12 * W * F.gap j := by
  have a := F.expect_mono j (f := fun A => S * smallMass (F.prob A) t - S/2)
    (g := fun A => 2 * F.recent (L.exposure F) A + 12 * W * F.diff A)
    fun A ha => by dsimp only; rw [F.diff_eq ha hj]; exact L.lower hw (F.law ha hj)
  rw [F.expect_sub, F.expect_const (by omega : j ≤ F.m), F.expect_scale,
      F.expect_add, F.expect_scale, F.expect_scale, F.expect_diff] at a
  exact a

theorem Scale.drop (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    (hj : j+1+1 < F.m) (hjn : j+1 ≤ n)
    (hi : 2*Real.log n - Real.log n/64 ≤ F.avgH j) :
    3*((j:ℝ)+1)*S ≤ 16 * F.gap (j+1) + 6 * F.gap j := by
  have h1 := s.many hw.small (by omega : j < F.m) hi
  have h2 := hw.gain (F := F) (by omega : j+1 < F.m)
  have h3 := hl.mean_bound hj
  have h4 : 3*S/8 ≤ 2*F.expect j (F.recent (L.exposure F)) + 12*W*F.gap j := by
    linarith only [h2, mul_le_mul_of_nonneg_left h1 hw.pos.le]
  have h5 : 16*((j:ℝ)+1)*W ≤ 1 := by
    have hh : (j:ℝ)+1 ≤ n := by exact_mod_cast hjn
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num))
      hw.top) s.damping
  linarith only [h3,mul_le_mul_of_nonneg_left h4 (show 0 ≤ (j:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right h5 (F.gap_nn (by omega : j+1 < F.m))]

end Reveal
