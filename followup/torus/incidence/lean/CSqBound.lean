import CSqWeighted
import CSqCharts
/-! A supersaturation inequality for arbitrary square tori. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

lemma split_agree (m n d : ℕ) (S : Board) :
    energy S (residue d d) ≤
      (agreeSet (good m n S) d).card + ((damage m n S).card:ℝ) := by
  have sub : agreeSet (S ×ˢ S) d ⊆ agreeSet (good m n S) d ∪ damage m n S := by
    intro e he
    obtain ⟨h,h1⟩ := mem_filter.mp he
    by_cases hh : e ∈ damage m n S
    · exact mem_union_right _ hh
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,hh⟩,h1⟩)
  rw [square_eq]
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

/-- Counts ordered pairs with a third collinear site. No primality or
no-three assumption and no distinctness assumption on the reductions. -/
theorem square (n : ℕ) (hn : 0 < n) (S : Board) :
    (S.card:ℝ) ≤ n + n.divisors.card * Real.sqrt ((S.card:ℝ)+(bad n n S).card) := by
  obtain ⟨A⟩ := exists_bundle n hn
  let v := fun d => ((agreeSet (good n n S) d).card:ℝ)
  rw [← mul_one (n:ℝ)]
  apply A.overlap hn v (Nat.cast_nonneg _) (Real.sqrt_nonneg _) zero_le_one
  · intro d hd _
    have hu := (square_lower S hd).trans (split_agree n n d S)
    rw [damage_card,Nat.cast_add] at hu
    exact estimate (Nat.cast_nonneg _) (Real.sqrt_nonneg _) (by positivity) hu
      (Real.sq_sqrt (by positivity)).symm.le
  · have e := weighted A (good n n S) (fun _ => 1) (fun _ => zero_le_one)
    simp only [sum_const,nsmul_eq_mul,mul_one] at e
    rw [mul_one,mul_comm]
    exact e.trans (A.F.score_bound S)

/-- A cyclic cap uses at most n + d(n) sqrt(N) points on a square torus. -/
theorem cap_square (n : ℕ) (hn : 0 < n) (S : Board) (hs : NoThree n n S) :
    (S.card:ℝ) ≤ n + n.divisors.card * Real.sqrt S.card := by
  simpa only [bad_empty hs,card_empty,Nat.cast_zero,add_zero] using square n hn S

end
end TorusCount
