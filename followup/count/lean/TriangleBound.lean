import TriangleCodes
open Finset
noncomputable section
namespace Reveal
namespace Sparse

variable {n : ℕ}

theorem harmonic (n : ℕ) : ∑ k ∈ Ioc 0 n, 1/(k:ℝ) ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
      ext; simp only [mem_Ioc,mem_insert]; omega
    rw [e,sum_insert (by simp)]
    rcases n.eq_zero_or_pos with he | hp
    · subst n; norm_num
    have hn : (0:ℝ) < n := by exact_mod_cast hp
    have h : 1/((n+1:ℕ):ℝ) ≤ Real.log ((n+1:ℕ):ℝ) - Real.log n := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith only [log_tangent (show 0 < (n:ℝ)+1 by positivity) hn]
    linarith only [h,ih]

theorem code_count (n b : ℕ) :
    (codes n b).card = n*n * (32*((b+1)*((n/b)*(n/b)))) := by
  simp [codes,Site,Flags,card_product]

theorem per_height (n b : ℕ) (hb : 0 < b) :
    ((codes n b).card:ℝ) ≤ 64*(n:ℝ)^4*(1/(b:ℝ)) := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have hp : (b:ℝ)+1 ≤ 2*b := by
    have : (1:ℝ) ≤ b := by exact_mod_cast hb
    linarith
  rw [code_count]
  push_cast
  calc
    _ ≤ (n:ℝ)*n*(32*((2*b)*((n/(b:ℝ))*(n/(b:ℝ))))) := by
      gcongr <;> exact Nat.cast_div_le
    _ = _ := by field_simp;ring

/-- A uniform bound for the number of ordered, distinct collinear triples. -/
theorem triangle_bound (n : ℕ) :
    ((triangles n).card:ℝ) ≤ 64*(n:ℝ)^4*(1 + Real.log n) := by
  have c : (triangles n).card ≤ ∑ b ∈ Ioc 0 n, (codes n b).card := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    exact sum_le_sum fun _ _ => card_image_le
  have h : ((triangles n).card:ℝ) ≤ ∑ b ∈ Ioc 0 n, ((codes n b).card:ℝ) := by
    exact_mod_cast c
  refine h.trans ((sum_le_sum fun b hb => per_height n b (mem_Ioc.mp hb).1).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic n) (by positivity)
end Sparse
end Reveal
