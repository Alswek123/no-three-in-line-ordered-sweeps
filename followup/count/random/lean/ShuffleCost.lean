import PoolCost

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

variable {n m r : ℕ} {U : Finset (Site n)} {A : Finset (Finset (Site n))}

theorem iterated_one (hn : 30000 ≤ Real.log n) : 1 ≤ Real.log (Real.log n) := by
  have h := log_tangent (show (0:ℝ) < 2 by norm_num) (show (0:ℝ) < 1 by norm_num)
  have u := Real.log_le_log (show (0:ℝ) < 2^2 by norm_num)
    (show (2:ℝ)^2 ≤ Real.log n by linarith)
  rw [Real.log_pow] at u
  rw [Real.log_one] at h
  norm_num at u
  linarith only [h,u]

theorem ratio (hp : 0 < n) (hn : 30000 ≤ Real.log r) (hm : 6 ≤ m)
    (hr : 1000000 * (n:ℝ)^2 * Real.log (Real.log r) ≤ (m:ℝ)^2 * Real.log r) :
    2 * (Real.log n - Real.log m) ≤ Real.log (Real.log r) := by
  have hq : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have b : (n:ℝ)^2 ≤ (m:ℝ)^2 * Real.log r := by
    linarith only [hr,sq_nonneg (n:ℝ),mul_le_mul_of_nonneg_left (iterated_one hn) (sq_nonneg (n:ℝ))]
  have l := Real.log_le_log (show 0 < (n:ℝ)^2 by positivity) b
  rw [Real.log_mul (by positivity) (by linarith : Real.log r ≠ 0),
    Real.log_pow, Real.log_pow] at l
  norm_num at l
  linarith only [l]

/-- Direct cost for any nonempty family, including the order of its elements. -/
theorem full_cost (hp : 0 < n) (hn : 30000 ≤ Real.log r) (hu : m ≤ 2*n)
    (ha : A.Nonempty) (hc : U.card ≤ n*r) (hA : ∀ T ∈ A, T.card = m ∧ legalSet T ∧ T ⊆ U) :
    (m:ℝ)*(m-1)*(m-2)*Real.log r ≤
       15000*(n:ℝ)^2*((m:ℝ)*(Real.log n + Real.log r - Real.log m + 2) - Real.log (A.card:ℝ)) := by
  let F : Family (Site n) := ⟨A,m,ha,fun T ht => (hA T ht).1⟩
  have h : 5500 ≤ Real.log r := by linarith
  have hs := for_pool hp h hc (F := F) (fun T ht => (hA T ht).2.2)
  have hk : 0 < Grid.levels r := by
    have h' : 0 < (Grid.levels r:ℝ) := by linarith [(Grid.level_bounds h).1]
    exact_mod_cast h'
  have hl := Grid.allowed (Grid.levels r) F (fun T ht => (hA T ht).2.1)
  have cc := cubic_cost hs (Grid.weights hp hk) hl hu
    (B := Real.log n + Real.log r + 1) (by linarith) hs.first
  change (m:ℝ)*(m-1)*(m-2)*Real.log r ≤
    15000*(n:ℝ)^2*((m:ℝ)*(Real.log n + Real.log r + 1) -
      (Real.log (A.card:ℝ) + ∑ i ∈ range m, Real.log ((m-i:ℕ):ℝ))) at cc
  linarith only [cc, mul_le_mul_of_nonneg_left (logs m) (sq_nonneg (n:ℝ))]

theorem log_tail (hp : 0 < n) (hn : 30000 ≤ Real.log r) (hm : 6 ≤ m) (hu : m ≤ 2*n)
    (hr : 1000000 * (n:ℝ)^2 * Real.log (Real.log r) ≤ (m:ℝ)^2 * Real.log r)
    (ha : A.Nonempty) (hc : U.card ≤ n*r) (hA : ∀ T ∈ A, T.card = m ∧ legalSet T ∧ T ⊆ U) :
    Real.log (A.card:ℝ) + (m:ℝ)*(Real.log (Real.log r) - Real.log r) ≤
      -((m:ℝ)^3 * Real.log r / (120000 * (n:ℝ)^2)) := by
  have a := iterated_one hn
  have b := ratio hp hn hm hr
  have c := full_cost hp hn hu ha hc hA
  have h6 : (6:ℝ) ≤ m := by exact_mod_cast hm
  have d : (m:ℝ)^2 ≤ 2*((m:ℝ)-1)*(m-2) := by
    nlinarith only [sq_nonneg ((m:ℝ)-6), h6]
  have hx : 0 < Real.log r := by linarith
  rw [← neg_div]
  apply (le_div_iff₀ (show 0 < 120000 * (n:ℝ)^2 by positivity)).mpr
  have u : 0 ≤ (m:ℝ)*(n:ℝ)^2 := by positivity
  linarith only [c,mul_le_mul_of_nonneg_left d (show 0 ≤ (m:ℝ)*Real.log r by positivity),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ (m:ℝ) by positivity),
    mul_le_mul_of_nonneg_left b u,mul_le_mul_of_nonneg_left a u,u]

theorem family_tail (hp : 0 < n) (hn : 30000 ≤ Real.log r) (hm : 6 ≤ m) (hu : m ≤ 2*n)
    (hr : 1000000 * (n:ℝ)^2 * Real.log (Real.log r) ≤ (m:ℝ)^2 * Real.log r)
    (hc : U.card ≤ n*r) (hA : ∀ T ∈ A, T.card = m ∧ legalSet T ∧ T ⊆ U) :
    (A.card:ℝ) * Real.exp ((m:ℝ)*(Real.log (Real.log r) - Real.log r)) ≤
      Real.exp (-((m:ℝ)^3 * Real.log r / (120000 * (n:ℝ)^2))) := by
  rcases A.eq_empty_or_nonempty with h|h
  · subst A
    simpa using (Real.exp_pos (-((m:ℝ)^3 * Real.log r / (120000 * (n:ℝ)^2)))).le
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr h
  apply (Real.log_le_iff_le_exp (mul_pos ha (Real.exp_pos _))).mp
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne',Real.log_exp]
  exact log_tail hp hn hm hu hr h hc hA

end Shuffle
end Reveal
