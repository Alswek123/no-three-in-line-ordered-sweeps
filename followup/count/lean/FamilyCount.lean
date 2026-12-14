import TotalDrop

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]

variable {I : Type} {L : Atlas V I} {w : I → ℝ} {S t W : ℝ} {n : ℕ} {F : Family V}

/-- Elementary logarithmic form of the factorial lower bound. -/
theorem logs (m : ℕ) :
    (m:ℝ)*Real.log m - m ≤ ∑ i ∈ range m, Real.log ((m-i : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rcases m.eq_zero_or_pos with h | h
    · subst m; norm_num
    have hp : (0:ℝ) < m := by exact_mod_cast h
    push_cast
    linarith [log_tangent hp (show 0 < (m:ℝ)+1 by positivity)]

theorem count (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    (hm : n ≤ F.m) (hm' : F.m ≤ 2*n) (hbig : 100000000 ≤ Real.log n) :
    Real.log (F.sets.card : ℝ) ≤ ((F.m:ℝ)-(n:ℝ)/1000000)*Real.log n := by
  have hs := reduced_sum s hw hl hm
  rw [F.all_entropy] at hs
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := s.side; omega)
  have hm1 : (n:ℝ) ≤ F.m := by exact_mod_cast hm
  have hm2 : (F.m:ℝ) ≤ 2*n := by exact_mod_cast hm'
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_log hn hm1)
    (show 0 ≤ (F.m:ℝ) by positivity)
  linarith only [hn,hs,logs F.m,hh,hm2,mul_le_mul_of_nonneg_left hbig hn.le]

end Reveal
