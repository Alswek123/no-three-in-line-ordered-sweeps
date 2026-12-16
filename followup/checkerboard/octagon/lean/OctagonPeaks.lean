import Octagon
import OctagonMatched
import OctagonOdd

namespace CheckSquare
open Prellberg Board
noncomputable section

/-- Reach the stated upper limit at arbitrarily large sizes. -/
def peaks (f : ℕ → ℕ) (z : ℝ) : Prop :=
  ∀ a : ℝ, a < z → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ a*m < f m

theorem peak_forward (r : Root) (h : peaks D (alpha r)) :
    peaks (O (alpha r)) 2 := by
  intro a ha M
  let η := 2-a
  have hp : 0 < η := by unfold η; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (32/η)
  rw [div_lt_iff₀ hp] at hN
  obtain ⟨n,hn,hD⟩ := h (alpha r - (1/20)*η^2) (sub_lt_self _ (by positivity)) (2*M+N+1)
  have hn' : 1 ≤ n := by omega
  let m := width (alpha r) n
  have w : 0.75*(n:ℝ) ≤ m := by
    linarith only [(width_spec r hn' 0).hi,
      mul_le_mul_of_nonneg_left (alpha_range r).1.le (Nat.cast_nonneg n)]
  have mm : M ≤ m := by
    have hh : 2*(M:ℝ) ≤ n := by exact_mod_cast (show 2*M ≤ n by omega)
    exact_mod_cast (show (M:ℝ) ≤ m by linarith [Nat.cast_nonneg (α:=ℝ) M])
  refine ⟨m,mm,?_⟩
  by_contra! H
  have t : 32 < (n:ℝ)*η :=
    hN.trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show N ≤ n by omega)) hp.le)
  let s := max 0 (2*(m:ℝ)-O (alpha r) m-8)
  have u : 0.5*(n:ℝ)*η ≤ s := by
    refine le_trans ?_ (le_max_right _ _)
    have v := mul_le_mul_of_nonneg_right w hp.le
    unfold η at t v ⊢
    linarith only [t,v,H]
  have f : 0.2375*s^2 ≤ (n:ℝ)*((n:ℝ)*alpha r-D n) + 2.65 := matched r hn'
  have d : (n:ℝ)*((n:ℝ)*alpha r-D n) ≤ (1/20)*((n:ℝ)*η)^2 := by
    linear_combination (n:ℝ)*hD.le
  have g : 0.25*((n:ℝ)*η)^2 ≤ s^2 := by
    convert pow_le_pow_left₀ (by positivity) u 2 using 1
    ring
  have q : (32:ℝ)^2 ≤ ((n:ℝ)*η)^2 := pow_le_pow_left₀ (by norm_num) t.le 2
  have loss : (9.6:ℝ) ≤ 2.65 := by
    linear_combination f + d + (19/80)*g + (3/320)*q
  norm_num at loss

theorem peak_backward (r : Root) (h : peaks (O (alpha r)) 2) :
    peaks D (alpha r) := by
  intro a ha M
  let η := (alpha r-a)/2
  have hp : 0 < η := by unfold η;linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (alpha r/η)
  rw [div_lt_iff₀ hp] at hN
  obtain ⟨m,hm,hO⟩ := h (2-η) (sub_lt_self _ hp) (M+N+10)
  let n := oddSide (alpha r) m
  have p := alpha_pos r
  have u : (n:ℝ) = 2*(↑⌊(m:ℝ)/alpha r⌋₊:ℝ)+1 := by simp [n,oddSide]
  have t : (n:ℝ)*alpha r ≤ 2*m+alpha r := by
    have f := (le_div_iff₀ p).mp (Nat.floor_le (show 0 ≤ (m:ℝ)/alpha r by positivity))
    linarith only [f,congrArg (fun y : ℝ => y*alpha r) u]
  have mn : (m:ℝ) ≤ n := by
    have f := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one ((m:ℝ)/alpha r))
    have g := mul_le_mul_of_nonneg_left (alpha_range r).2.le (Nat.cast_nonneg n)
    have b : 10 ≤ (m:ℝ) := by exact_mod_cast (show 10 ≤ m by omega)
    linarith only [f,b,g,(alpha_range r).2,congrArg (fun y : ℝ => y*alpha r) u]
  have mm : m ≤ n := by exact_mod_cast mn
  refine ⟨n,by omega,?_⟩
  have d : (O (alpha r) m:ℝ) ≤ D n := Nat.cast_le.mpr (inverse m p)
  have e : alpha r < (m:ℝ)*η :=
    hN.trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show N ≤ m by omega)) hp.le)
  have q := mul_le_mul_of_nonneg_right mn hp.le
  unfold η at hO e q
  linarith only [hO,e,q,t,d]

theorem subsequence (z : ℝ) (hz : middleRoot z) :
    peaks D z ↔ peaks (O z) 2 := by
  obtain ⟨r⟩ := rootExists
  have a := root_order r
  have b : z = alpha r := root_unique hz a
  rw [b]
  exact ⟨peak_forward r, peak_backward r⟩

#print axioms CheckSquare.subsequence
end
end CheckSquare
