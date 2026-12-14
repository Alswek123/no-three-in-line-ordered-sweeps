import RevealMain
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]
variable {I : Type} {L : Atlas V I} {w : I → ℝ} {S t W : ℝ} {n : ℕ} {F : Family V}
theorem drop_twice (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    {j : ℕ} (hj : j+1+1 < F.m) (hjn : j+1 ≤ 2*n)
    (hi : 2*Real.log n - Real.log n/64 ≤ F.avgH j) :
    3*((j:ℝ)+1)*S ≤ 16 * F.gap (j+1) + 12 * F.gap j := by
  have h1 := s.many hw.small (by omega : j < F.m) hi
  have h2 := hw.gain (F := F) (by omega : j+1 < F.m)
  have h3 := hl.mean_bound hj
  have h4 : 3*S/8 ≤ 2*F.expect j (F.recent (L.exposure F)) + 12*W*F.gap j := by
    linarith only [h2, mul_le_mul_of_nonneg_left h1 hw.pos.le]
  have h5 : 16*((j:ℝ)+1)*W ≤ 2 := by
    have hh : (j:ℝ)+1 ≤ 2*n := by exact_mod_cast hjn
    linarith only [s.damping,mul_le_mul_of_nonneg_right hh hw.top]
  linarith only [h3,mul_le_mul_of_nonneg_left h4 (show 0 ≤ (j:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right h5 (F.gap_nn (by omega : j+1 < F.m))]

theorem two_drops (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    (k : ℕ) (hkm : k+1 < F.m) (hkn : F.m ≤ 2*n)
    (he : 2*Real.log n - Real.log n/64 ≤ F.avgH (k+1)) :
    3*(k:ℝ) * (k+1) * S ≤
    32*(F.avgH 1 - F.avgH (k+1)) + 24*(F.avgH 0 - F.avgH k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := le_trans he (F.decreases (show k+1 ≤ k+1+1 by omega) hkm)
    have h1 := ih (by omega) h
    have h2 := drop_twice s hw hl hkm (by omega)
      (he.trans (F.decreases (show k ≤ k+1+1 by omega) hkm))
    unfold Family.gap at h2
    push_cast
    linarith

theorem step_cost (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    (hm : F.m ≤ 2*n) {B : ℝ} (hb : 2*Real.log n - Real.log n/128 ≤ B)
    (hf : ∀ {i}, i < F.m → F.avgH i ≤ B) (j : ℕ) (hj : j < F.m) :
    ((j:ℝ)*((j:ℝ)-1))*Real.log n ≤
    5000*(n:ℝ)^2*(B - F.avgH j) := by
  have L0 : 0 ≤ Real.log n := by linarith [s.large]
  have d0 := sub_nonneg.mpr (hf hj)
  have d1 := mul_nonneg (sq_nonneg (n:ℝ)) d0
  by_cases q : 2*Real.log n - Real.log n/64 ≤ F.avgH j
  · cases j with
    | zero => simp only [Nat.cast_zero,zero_mul]; linarith only [d1]
    | succ k =>
      have a := two_drops s hw hl k hj hm q
      have b := F.decreases (show k ≤ k+1 by omega) hj
      have h0 := hf (show 0 < F.m by omega)
      have h1 := hf (show 1 < F.m by omega)
      have g : 3*(k:ℝ) * (k+1) * S ≤ 56*(B - F.avgH (k+1)) := by
        linarith only [a,b,h0,h1]
      push_cast
      linarith only [d1,mul_le_mul_of_nonneg_left g (sq_nonneg (n:ℝ)),
        mul_le_mul_of_nonneg_left s.density (show 0 ≤ (k:ℝ)*(k+1) by positivity)]
  · have hu : (j:ℝ) ≤ 2*n := by exact_mod_cast (show j ≤ 2*n by omega)
    have hj2 : (j:ℝ)*(j-1) ≤ 4*(n:ℝ)^2 := by
      nlinarith only [pow_le_pow_left₀ (show 0 ≤ (j:ℝ) by positivity) hu 2,
        show 0 ≤ (j:ℝ) by positivity]
    linarith only [mul_nonneg (sq_nonneg (n:ℝ)) L0,mul_le_mul_of_nonneg_right hj2 L0,
      mul_le_mul_of_nonneg_left hb (sq_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_left (not_le.mp q).le (sq_nonneg (n:ℝ))]

theorem poly_sum (m : ℕ) :
    ∑ j ∈ range m, (j:ℝ)*(j-1) = (m:ℝ)*(m-1)*(m-2)/3 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem cubic_cost (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    (hm : F.m ≤ 2*n) {B : ℝ} (hb : 2*Real.log n - Real.log n/128 ≤ B)
    (hf : ∀ {i}, i < F.m → F.avgH i ≤ B) :
    (F.m:ℝ)*(F.m-1)*(F.m-2)*Real.log n ≤
      15000*(n:ℝ)^2*((F.m:ℝ)*B -
        (Real.log (F.sets.card:ℝ) + ∑ i ∈ range F.m, Real.log ((F.m-i:ℕ):ℝ))) := by
  have h := sum_le_sum (s := range F.m) fun j hj =>
    step_cost s hw hl hm hb hf j (mem_range.mp hj)
  rw [← sum_mul,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
      F.all_entropy,poly_sum] at h
  linarith only [h]

end Reveal
