import RevealDrop

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]

variable {I : Type} {L : Atlas V I} {w : I → ℝ} {S t W : ℝ} {n : ℕ} {F : Family V}

theorem drop_sum (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    (k : ℕ) (hkm : k+1 < F.m) (hkn : k+1 ≤ n)
    (he : 2*Real.log n - Real.log n/64 ≤ F.avgH (k+1)) :
    3*(k:ℝ) * (k+1) * S ≤
    32*(F.avgH 1 - F.avgH (k+1)) + 12*(F.avgH 0 - F.avgH k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := le_trans he (F.decreases (show k+1 ≤ k+1+1 by omega) hkm)
    have h1 := ih (by omega) (by omega) h
    have h2 := s.drop hw hl hkm (by omega : k+1 ≤ n)
      (he.trans (F.decreases (show k ≤ k+1+1 by omega) hkm))
    unfold Family.gap at h2
    push_cast
    linarith

theorem middle_drop (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    (hm : n ≤ F.m) : F.avgH (n/2) ≤ 2*Real.log n - Real.log n/400000 := by
  have hn := s.side
  let k := n/2-1
  have ek : n/2 = k+1 := by unfold k; omega
  rw [ek]
  by_contra! hx
  have hkm : k+1 < F.m := by omega
  have a := drop_sum s hw hl k hkm (by omega)
    (by linarith only [hx,s.large])
  have h0 := s.first F (show 0 < F.m by omega)
  have h1 := s.first F (show 1 < F.m by omega)
  have h2 := F.decreases (show k ≤ k+1 by omega) hkm
  have h3 : (n:ℝ) ≤ 3 * k := by exact_mod_cast (show n ≤ 3*k by omega)
  have h4 : (n:ℝ)^2 ≤ 9 * (k:ℝ) * (k+1) := by
    nlinarith [pow_le_pow_left₀ (show 0 ≤ (n:ℝ) by positivity) h3 2]
  linarith only [a,h0,h1,h2,hx,s.density,s.large,mul_le_mul_of_nonneg_right h4 hw.pos.le]

theorem reduced_sum (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    (hm : n ≤ F.m) :
    ∑ j ∈ range F.m, F.avgH j ≤ (F.m:ℝ)*(2*Real.log n) -
      (n:ℝ)*Real.log n/800000 := by
  have a := middle_drop s hw hl hm
  let k := n/2
  have hk : k ≤ F.m := by unfold k; omega
  let d := F.m - k
  have hd : k+d = F.m := by unfold d; omega
  have hdn : (n:ℝ) ≤ 2*d := by exact_mod_cast (show n ≤ 2*d by unfold d k;omega)
  have hfirst : ∑ i ∈ range k, F.avgH i ≤ (k:ℝ)*(2*Real.log n) := by
    simpa using (sum_le_sum (s := range k) fun i hi =>
      s.first F ((mem_range.mp hi).trans_le hk))
  have hlast : ∑ i ∈ range d, F.avgH (k+i) ≤
      (d:ℝ)*(2*Real.log n-Real.log n/400000) := by
    have he (i : ℕ) (hi : i ∈ range d) : F.avgH (k+i) ≤
        2*Real.log n-Real.log n/400000 :=
      (F.decreases (Nat.le_add_right k i)
        (by have := mem_range.mp hi; omega)).trans a
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum he
  rw [← hd,sum_range_add]
  push_cast
  linarith only [hfirst,hlast, mul_le_mul_of_nonneg_right hdn
    (show 0 ≤ Real.log n by linarith [s.large])]

end Reveal
