import OctagonMap
import OctagonMass

namespace CheckSquare
open Board Prellberg Prellberg.Conic
noncomputable section

variable {m k n : ℕ}

theorem outsideTail (a : Point) (h : ¬inside n m a) (z : ℝ) :
    (m:ℝ)/n-z/2 ≤ tail z n a := by
  unfold inside at h
  push_neg at h
  unfold tail
  by_cases v : |a.1+a.2+1-(n:ℤ)| < m
  · have c : (m:ℝ) ≤ |(a.1:ℝ)-a.2| := by exact_mod_cast h v
    linarith [div_le_div_of_nonneg_right c (Nat.cast_nonneg n),
        le_max_left (0:ℝ) (|(a.1:ℝ)+a.2+1-n|/n-z/2),
        le_max_right (0:ℝ) (|(a.1:ℝ)-a.2|/n-z/2)]
  have c : (m:ℝ) ≤ |(a.1:ℝ)+a.2+1-n| := by exact_mod_cast le_of_not_gt v
  linarith [div_le_div_of_nonneg_right c (Nat.cast_nonneg n),
    le_max_right (0:ℝ) (|(a.1:ℝ)+a.2+1-n|/n-z/2),
    le_max_left (0:ℝ) (|(a.1:ℝ)-a.2|/n-z/2)]

/-- Quantitative transfer to a finite clipped board. -/
theorem transfer (r : Root) (hn : 1 ≤ n) (hk : n+1 ≤ k)
    {t : ℝ} (ht : 0 ≤ t) (hm : alpha r/2+t ≤ (m:ℝ)/n) :
    (D n:ℝ) + 1.46*t*((D n:ℝ)-most (octagon m k)) ≤
      (n:ℝ)*alpha r + 17/(10*n) := by
  obtain ⟨e,he,S,sub,legal,c⟩ := maxColour n
  rw [← c]
  let U := S.filter (fun a => ¬ inside n m a)
  have a : (S.card:ℝ)-most (octagon m k) ≤ (U.card:ℝ) := by
    rw [sub_le_iff_le_add]
    have b := rotated (m:=m) sub legal hk
    have d : (S.filter (inside n m)).card + U.card = S.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (inside n m)
    exact_mod_cast (show S.card ≤ U.card + most (octagon m k) by omega)
  have b : (U.card:ℝ)*t ≤ ∑ q ∈ S, tail (alpha r) n q := by
    calc
      _ = ∑ _q ∈ U, t := by simp
      _ ≤ ∑ q ∈ U, tail (alpha r) n q := by
        apply Finset.sum_le_sum
        intro q hq
        exact le_trans (by linarith only [hm])
          (outsideTail q (Finset.mem_filter.mp hq).2 (alpha r))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun q _ _ => tail_nonneg _ _ _)
  refine le_trans ?_ (concentration r hn he sub legal)
  linarith only [mul_le_mul_of_nonneg_right a ht,b]

end
end CheckSquare
