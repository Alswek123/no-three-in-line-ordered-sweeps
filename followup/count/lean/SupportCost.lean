import SparseUpper
import SparseProblem
open Finset
noncomputable section
namespace Reveal
variable {n m : ℕ} {U : Finset (Site n)}

theorem supported_first (hp : 0 < U.card) (F : Family (Site n))
    (hs : ∀ T ∈ F.sets, T ⊆ U) {j : ℕ} (hj : j < F.m) :
    F.avgH j ≤ Real.log U.card := by
  apply le_trans (F.decreases (Nat.zero_le _) hj)
  have h0 : 0 < F.m := by omega
  have z (x : Site n) (hx : x ∉ U) : F.prob ∅ x = 0 := by
    have hh : ¬ 0 < F.count (insert x ∅) := by
      intro hc
      obtain ⟨T,hT,hx'⟩ := F.support.mp hc
      exact hx (hs T hT (hx' (mem_insert_self _ _)))
    have he := le_antisymm (le_of_not_gt hh) (F.nonneg (insert x ∅))
    unfold Family.prob Family.hits
    rw [if_neg (by simp),he,zero_div]
  let D := (U.card:ℝ)⁻¹
  have hp' : (0:ℝ) < U.card := by exact_mod_cast hp
  have hd : 0 < D := by unfold D; positivity
  have hn : ∑ x ∈ U, F.prob ∅ x = 1 := by
    rw [sum_subset (subset_univ U) (fun x _ hx => z x hx)]
    exact F.norm F.start h0
  have bd (x : Site n) (_ : x ∈ U) :
      -(F.prob ∅ x * Real.log (F.prob ∅ x)) ≤
        -Real.log D * F.prob ∅ x + D - F.prob ∅ x := by
    rcases (F.nn ∅ x).eq_or_lt with h | h
    · rw [← h]; simpa using hd.le
    linarith [log_tangent h hd]
  have v := sum_le_sum bd
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hn, mul_one,
      sum_const, nsmul_eq_mul, sum_subset (subset_univ U)
        (fun x _ hx => by rw [z x hx,zero_mul,neg_zero])] at v
  unfold D at v
  rw [Real.log_inv,neg_neg,mul_inv_cancel₀ hp'.ne',add_sub_cancel_right] at v
  exact v

theorem dense_upper (hn : 120000 ≤ Real.log n) (hm : 3 ≤ m) (hu : m ≤ 2*n)
    (hd : n^2 ≤ 4*U.card) (A : Finset (Finset (Site n))) (ha : A.Nonempty)
    (hA : ∀ T ∈ A, T ⊆ U ∧ T.card = m ∧ legalSet T) :
    (m:ℝ)*(m-1)*(m-2)*Real.log n ≤
      30000*(n:ℝ)^2*(Real.log (U.card.choose m:ℝ) - Real.log (A.card:ℝ)) := by
  let F : Family (Site n) := ⟨A,m,ha,fun T ht => (hA T ht).2.1⟩
  have hl0 : 5500 ≤ Real.log n := by linarith
  have hg := Grid.big hl0
  have hp : 0 < n := by omega
  have hN : 2*m ≤ U.card := by nlinarith
  have up : 0 < U.card := by omega
  have u0 : (0:ℝ) < U.card := by exact_mod_cast up
  have hk : 0 < Grid.levels n := by
    have h : 0 < (Grid.levels n:ℝ) := by linarith [(Grid.level_bounds hl0).1]
    exact_mod_cast h
  have hl := Grid.allowed (Grid.levels n) F (fun T ht => (hA T ht).2.2)
  have hd' : (n:ℝ)^2 ≤ 4*U.card := by exact_mod_cast hd
  have hb : 2*Real.log n - Real.log n/128 ≤ Real.log U.card := by
    have h := Real.log_le_log (show (0:ℝ) < (n:ℝ)^2 by positivity) hd'
    rw [Real.log_pow,Real.log_mul (by norm_num) u0.ne'] at h
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have cc := cubic_cost (Grid.scale hl0) (Grid.weights hp hk) hl hu hb
    (fun {_} hj => supported_first up F (fun T ht => (hA T ht).1) hj)
  change (m:ℝ)*(m-1)*(m-2)*Real.log n ≤
    15000*(n:ℝ)^2*((m:ℝ)*Real.log U.card -
      (Real.log (A.card:ℝ) + ∑ i ∈ range m, Real.log ((m-i:ℕ):ℝ))) at cc
  have hc := distinct_cost hN
  rw [← log_choice (by omega : m ≤ U.card)] at hc
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have t : 120000 ≤ ((m:ℝ)-2)*Real.log n := by
    nlinarith only [hn, mul_nonneg (sub_nonneg.mpr hm') (le_trans (by norm_num) hn)]
  have w : 0 ≤ (m:ℝ)*(m-1) := mul_nonneg (by positivity) (by linarith)
  have hh : (n:ℝ)^2*((m:ℝ)*Real.log U.card -
      (Real.log (U.card.choose m:ℝ) + ∑ i ∈ range m, Real.log ((m-i:ℕ):ℝ))) ≤ 4*((m:ℝ)*(m-1)) := by
    have hsmall : (n:ℝ)^2 ≤ 4*U.card := hd'
    by_cases b : 0 ≤ (m:ℝ)*Real.log U.card -
      (Real.log (U.card.choose m:ℝ) + ∑ i ∈ range m, Real.log ((m-i:ℕ):ℝ))
    · linarith only [hc,mul_le_mul_of_nonneg_right hsmall b]
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_le.mp b).le)
        (mul_nonneg (by norm_num) w)
  linarith only [cc,hh,mul_le_mul_of_nonneg_right t w]

end Reveal
