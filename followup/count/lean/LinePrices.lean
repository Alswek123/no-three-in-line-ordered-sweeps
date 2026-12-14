import GridLines
import RevealDrop

open Finset
noncomputable section
namespace Reveal



namespace Grid

def price (n k : ℕ) : ℝ := 1 / (4*(n:ℝ)*radius k)
def w (n : ℕ) (i : Index) := price n i.1.1
def t (n K : ℕ) : ℝ := 1/(32*(n:ℝ)*4^K)
def W (n : ℕ) : ℝ := 1/(16*(n:ℝ))
def total (n K : ℕ) : ℝ := ∑ v ∈ slopes K, price n v.1 ^ 2

variable {n K : ℕ}

theorem through (K : ℕ) (x : Site n) :
    ∑ i ∈ (grid K n).J, (if x ∈ (grid K n).line i then w n i ^ 2 else 0) =
      total n K := by
  change ∑ i ∈ pencils K n, (if x ∈ fiber n i then w n i ^ 2 else 0) = _
  rw [pencils,sum_sigma,total]
  refine sum_congr rfl fun v hv => ?_
  have hb : v.2 ∈ block v.1 := (mem_sigma.mp hv).2
  simp only [fiber_mem, w]
  simp [dot_range hb x]

theorem cube (hn : 0 < n) (K : ℕ) :
    ∑ i ∈ (grid K n).J, w n i ^ 3 = total n K/2 := by
  change ∑ i ∈ pencils K n, w n i ^ 3 = _
  rw [pencils,sum_sigma,total,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  simp only [w, sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  unfold price
  have hr : 0 < (radius v.1:ℝ) := by unfold radius; positivity
  field_simp
  ring

theorem volume (hn : 0 < n) (K : ℕ) :
    (3:ℝ)*K ≤ 256*(n:ℝ)^2 * total n K := by
  rw [total,slopes,sum_sigma,mul_sum]
  have hh : (3:ℝ)*K = ∑ _k ∈ range K, (3:ℝ) := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  rw [hh]
  refine sum_le_sum fun k _ => ?_
  change (3:ℝ) ≤ 256*(n:ℝ)^2 * (∑ _v ∈ block k, (price n k)^2)
  rw [sum_const,nsmul_eq_mul]
  change (3:ℝ) ≤ 256*(n:ℝ)^2 * (((block k).card:ℝ) * (price n k)^2)
  have hs : 0 < (radius k:ℝ) := by unfold radius; positivity
  unfold price
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (block_count k) (sq_nonneg (n:ℝ))]

theorem powers (hn : 0 < n) {i : Index} (hi : i ∈ (grid K n).J) :
    8*t n K ≤ w n i ∧ w n i ≤ W n := by
  have h := mem_range.mp (mem_sigma.mp (mem_sigma.mp
    (show i ∈ pencils K n from hi)).1).1
  have he : (radius i.1.1:ℝ) ≤ 4^K := by
    exact_mod_cast (show radius i.1.1 ≤ 4^K from Nat.pow_le_pow_right (by decide) h)
  have hr : 4 ≤ (radius i.1.1:ℝ) := by
    have hr : 4 ≤ radius i.1.1 := by
      simpa [radius] using (Nat.pow_le_pow_right (show 0 < 4 by decide)
        (show 1 ≤ i.1.1+1 by omega))
    exact_mod_cast hr
  have hp : 0 < (radius i.1.1:ℝ) := by linarith
  unfold t w price W
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ) by positivity)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ (n:ℝ) by positivity)]

theorem weights (hn : 0 < n) (hk : 0 < K) :
    (grid K n).Weights (w n) (total n K) (t n K) (W n) := by
  refine ⟨by unfold t; positivity, fun _ hi => (powers hn hi).1,
    fun _ hi => (powers hn hi).2,by unfold W; positivity,(cube hn K).le,?_,through K⟩
  have h := lt_of_lt_of_le (show (0:ℝ) < 3*K by positivity) (volume hn K)
  exact pos_of_mul_pos_right h (by positivity)

end Grid
end Reveal
