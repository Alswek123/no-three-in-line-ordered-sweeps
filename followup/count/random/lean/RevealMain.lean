import LinePrices
import FamilyCount

open Finset
noncomputable section
namespace Reveal



namespace Grid

def levels (n : ℕ) := ⌊Real.log n / 3⌋₊

theorem big {n : ℕ} (h : 5500 ≤ Real.log n) : 100 ≤ n := by
  rcases n.eq_zero_or_pos with hn | hn
  · subst n; norm_num at h
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < n by exact_mod_cast hn)
  have h2 : (100:ℝ) ≤ n := by linarith
  exact_mod_cast h2

theorem level_bounds {n : ℕ} (h : 5500 ≤ Real.log n) :
    Real.log n ≤ (301/100)*(levels n:ℝ) ∧ (levels n:ℝ) ≤ Real.log n/3 := by
  unfold levels
  have ht := Nat.lt_floor_add_one (Real.log n/3)
  exact ⟨by linarith,Nat.floor_le (by linarith)⟩

theorem scale {n : ℕ} (h : 5500 ≤ Real.log n) :
    Scale (Site n) n (total n (levels n)) (t n (levels n)) (W n) := by
  have hn : 0 < n := by have := big h; omega
  obtain ⟨hl,hu⟩ := level_bounds h
  refine ⟨big h,h, by simp [Site],?_,?_,?_⟩
  · rw [t,one_div,Real.log_inv, neg_neg,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have a := Real.log_le_sub_one_of_pos (show 0 < (32:ℝ) by norm_num)
    have b : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ (levels n:ℝ) by positivity)]
  · linarith [volume hn (levels n)]
  · unfold W
    field_simp

end Grid

theorem power_saving : countStatement := by
  intro n m hn hm hu A ha hA
  let F : Family (Site n) := ⟨A,m,ha,fun T ht => (hA T ht).1⟩
  have hsmall : 5500 ≤ Real.log n := by linarith
  have hp : 0 < n := by have := Grid.big hsmall; omega
  have hk : 0 < Grid.levels n := by
    have h : 0 < (Grid.levels n:ℝ) := by linarith [(Grid.level_bounds hsmall).1]
    exact_mod_cast h
  have hl := Grid.allowed (Grid.levels n) F (fun T ht => (hA T ht).2)
  exact count (Grid.scale hsmall) (Grid.weights hp hk) hl hm hu hn

end Reveal
