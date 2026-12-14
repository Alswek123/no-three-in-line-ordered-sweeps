import GrowthCost

open Finset
noncomputable section
namespace Reveal

theorem log_choice {N m : ℕ} (h : m ≤ N) :
    Real.log (N.choose m:ℝ) + ∑ k ∈ range m, Real.log ((m-k:ℕ):ℝ) =
      ∑ k ∈ range m, Real.log ((N-k:ℕ):ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 0 < (N.choose m:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ N)
    have hq : 0 < (N.choose (m+1):ℝ) := by exact_mod_cast Nat.choose_pos h
    have hm : 0 < ((m+1:ℕ):ℝ) := by positivity
    have hk : 0 < ((N-m:ℕ):ℝ) := by exact_mod_cast (show 0 < N-m by omega)
    have hw : (N.choose (m+1):ℝ)*((m+1:ℕ):ℝ) = (N.choose m:ℝ)*((N-m:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N m
    have hv := congrArg Real.log hw
    rw [Real.log_mul hq.ne' hm.ne',Real.log_mul hp.ne' hk.ne'] at hv
    rw [sum_range_succ',sum_range_succ]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    linarith only [ih (by omega),hv]

theorem twice_sum (m : ℕ) :
    ∑ k ∈ range m, 2*(k:ℝ) = (m:ℝ)*(m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem distinct_cost {N m : ℕ} (h : 2*m ≤ N) :
    (N:ℝ)*((m:ℝ)*Real.log N - ∑ k ∈ range m, Real.log ((N-k:ℕ):ℝ)) ≤
      (m:ℝ)*(m-1) := by
  have h1 (k : ℕ) (hk : k ∈ range m) :
      (N:ℝ)*(Real.log N - Real.log ((N-k:ℕ):ℝ)) ≤ 2*k := by
    have hk' := mem_range.mp hk
    have hx : (0:ℝ) < ((N-k:ℕ):ℝ) := by exact_mod_cast (show 0 < N-k by omega)
    have hy : ((N-k:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sub_le _ _
    have l := log_tangent hx (lt_of_lt_of_le hx hy)
    have a : (N:ℝ) ≤ 2*((N-k:ℕ):ℝ) := by exact_mod_cast (show N ≤ 2*(N-k) by omega)
    have e : (N:ℝ) = ((N-k:ℕ):ℝ) + (k:ℝ) := by exact_mod_cast (show N = N-k+k by omega)
    linarith only [e,l,mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (Real.log_le_log hx hy))]
  have z := sum_le_sum h1
  rwa [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,twice_sum] at z

/-- Two draws give an entropy saving throughout the range of set sizes.
The falling product and the factor n² are kept outside the logarithms. -/
theorem all_sizes {n m : ℕ} (hn : 5500 ≤ Real.log n) (hu : m ≤ 2*n)
    (A : Finset (Finset (Site n))) (ha : A.Nonempty)
    (hA : ∀ T ∈ A, T.card = m ∧ legalSet T) :
    (m:ℝ)*(m-1)*(((m:ℝ)-2)*Real.log n - 15000) ≤
      15000*(n:ℝ)^2*(Real.log ((n^2).choose m:ℝ) - Real.log (A.card:ℝ)) := by
  let F : Family (Site n) := ⟨A,m,ha,fun T ht => (hA T ht).1⟩
  have hg := Grid.big hn
  have hp : 0 < n := by omega
  have hk : 0 < Grid.levels n := by
    have h : 0 < (Grid.levels n:ℝ) := by linarith [(Grid.level_bounds hn).1]
    exact_mod_cast h
  have hl := Grid.allowed (Grid.levels n) F (fun T ht => (hA T ht).2)
  have cc := cubic_cost (Grid.scale hn) (Grid.weights hp hk) hl hu (B := 2*Real.log n)
    (by linarith) (fun {_} hi => (Grid.scale hn).first F hi)
  change (m:ℝ)*(m-1)*(m-2)*Real.log n ≤
    15000*(n:ℝ)^2*((m:ℝ)*(2*Real.log n) -
      (Real.log (A.card:ℝ) + ∑ i ∈ range m, Real.log ((m-i:ℕ):ℝ))) at cc
  have hN : 2*m ≤ n^2 := by nlinarith
  have hc := distinct_cost hN
  rw [← log_choice (by omega : m ≤ n^2)] at hc
  rw [Nat.cast_pow,Real.log_pow] at hc
  norm_num only [Nat.cast_ofNat] at hc
  linarith only [hc,cc]

theorem sparse_upper {n m : ℕ} (hn : 30000 ≤ Real.log n) (hm : 3 ≤ m) (hu : m ≤ 2*n)
    (A : Finset (Finset (Site n))) (ha : A.Nonempty)
    (hA : ∀ T ∈ A, T.card = m ∧ legalSet T) :
    (m:ℝ)*(m-1)*(m-2)*Real.log n ≤
      30000*(n:ℝ)^2*(Real.log ((n^2).choose m:ℝ) - Real.log (A.card:ℝ)) := by
  have h := all_sizes (by linarith : 5500 ≤ Real.log n) hu A ha hA
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have t : 30000 ≤ ((m:ℝ)-2)*Real.log n := by
    nlinarith only [hn, mul_nonneg (sub_nonneg.mpr hm') (le_trans (by norm_num) hn)]
  linarith only [h,mul_le_mul_of_nonneg_left t (show 0 ≤ (m:ℝ)*(m-1) from
    mul_nonneg (by positivity) (by linarith))]
end Reveal
