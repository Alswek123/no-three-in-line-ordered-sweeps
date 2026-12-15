import Doubled
import IntegerGap
open Board Prellberg Finset

namespace Rectangle
noncomputable section

lemma two_by_three {e : ℤ} {S : Finset Pt} (h : box 2 e S) : S.card ≤ 3 := by
  have h1 : S.card ≤ (Finset.Ico (0:ℤ) 3).card := by
    apply card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      have := h p hp
      rw [mem_Ico]
      omega
    · intro a ha b hb e
      have i := h a ha
      have j := h b hb
      change a.2=b.2 at e
      exact Prod.ext (by omega) e
  simpa using h1

lemma strict_double {q : ℕ} {e : ℤ} {S : Finset Pt} (r : Root)
    (h : box q e S) (k : lines S) :
    2*(S.card:ℝ) < (2*(q:ℝ)+1)*alpha r-1/(3000*Real.sqrt (2*(q:ℝ)+1)) := by
  by_cases hq : q=2
  · subst q
    have a : (S.card:ℝ) ≤ 3 := by exact_mod_cast two_by_three h
    norm_num
    have z : 1 ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have t : 1/(3000*Real.sqrt 5) ≤ 1/3000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    norm_num at t
    linarith only [a,t,(alpha_range r).1]
  obtain ⟨T,sub,c,d⟩ := doubled h k
  have m := gap_four (r:=r) (by omega : 1≤2*q+1) (Or.inr rfl)
    (by omega) sub (indicator sub c)
  rw [d] at m
  push_cast at m
  exact m

/-- For either colour of every q by q+1 rectangle, after imposing only the
four line capacities, the deficit is strict at the mean side length. -/
theorem rectangle_gap :
    ∃ z : ℝ, middleRoot z ∧ ∀ q : ℕ, ∀ e : ℤ, ∀ S : Finset (ℤ × ℤ),
      box q e S → lines S →
      (S.card:ℝ) < (q + 1/2:ℝ)*z - 1/(6000 * Real.sqrt (2*(q:ℝ)+1)) := by
  obtain ⟨r⟩ := rootExists
  refine ⟨alpha r, root_order r, fun q e S h k => ?_⟩
  have a := strict_double r h k
  have t : 1/(3000*Real.sqrt (2*(q:ℝ)+1)) =
      2*(1/(6000 * Real.sqrt (2*(q:ℝ)+1))) := by ring
  rw [t] at a
  linarith only [a]

#print axioms strict_double
#print axioms rectangle_gap
end
end Rectangle
