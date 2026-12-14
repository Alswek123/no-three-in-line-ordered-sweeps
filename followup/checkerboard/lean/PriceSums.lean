import GridLower

/-! Averaging prices on disjoint unit intervals. An offset of half
a unit suffices at each end for one average, one unit for two. -/
open MeasureTheory intervalIntegral
namespace Board.Grid
noncomputable section

def mean (F : ℝ → ℝ) (x : ℝ) := avg fun u => F (x+u)
def cut (P : ℝ → ℝ) (s x : ℝ) := max 0 (P (x/s))

theorem mean_eq (F : ℝ → ℝ) (x : ℝ) : mean F x = ∫ t in (x-1/2)..(x+1/2), F t := by
  unfold mean avg
  rw [integral_comp_add_left,sub_eq_add_neg]

theorem mean_cont {F : ℝ → ℝ} (h : Continuous F) : Continuous (mean F) := by
  unfold mean avg
  apply continuous_parametric_intervalIntegral_of_continuous _ continuous_const
  unfold Function.uncurry
  fun_prop

theorem mean_nn {F : ℝ → ℝ} (h : ∀ x, 0 ≤ F x) (x : ℝ) : 0 ≤ mean F x :=
  intervalIntegral.integral_nonneg order (fun _ _ => h _)

theorem cut_nn (P : ℝ → ℝ) (s x : ℝ) : 0 ≤ cut P s x := le_max_left _ _
theorem cut_cont {P : ℝ → ℝ} (h : ValidPrice P) (s : ℝ) : Continuous (cut P s) := by
  have := h.1
  unfold cut
  fun_prop

theorem cut_cost {P : ℝ → ℝ} (hp : ValidPrice P) {s : ℝ} (hs : 0 < s) :
    (∫ t in -s..s, cut P s t) = s*toll P := by
  have e : (∫ t in -s..s, cut P s t) = ∫ t in -s..s, P (t/s) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith : -s ≤ s)]
    intro t ht
    exact max_eq_right (hp.2 _ (abs_le.mpr ⟨(le_div_iff₀ hs).mpr (by linarith [ht.1]),
      (div_le_iff₀ hs).mpr (by linarith [ht.2])⟩))
  rw [e,integral_comp_div P hs.ne',neg_div,div_self hs.ne',smul_eq_mul]
  rfl

theorem cost_once {F : ℝ → ℝ} (hc : Continuous F) (hp : ∀ x, 0 ≤ F x)
    (b : ℝ) (S : Finset ℤ) {l r : ℝ} (lr : l ≤ r)
    (inside : ∀ i ∈ S, l ≤ (i:ℝ)+b-1/2 ∧ (i:ℝ)+b+1/2 ≤ r) :
    (∑ i ∈ S, mean F (i+b)) ≤ ∫ x in l..r, F x := by
  induction S using Finset.induction_on_min generalizing l with
  | h0 =>
    rw [Finset.sum_empty]
    exact intervalIntegral.integral_nonneg lr fun _ _ => hp _
  | step a S ha ih =>
    have hx : a ∉ S := fun h => lt_irrefl _ (ha a h)
    obtain ⟨hs,ht⟩ := inside a (Finset.mem_insert_self _ _)
    have right := ih ht (by
      intro i hi
      have ki : (a:ℝ)+1 ≤ i := by exact_mod_cast (show a+1 ≤ i by have := ha i hi; omega)
      exact ⟨by linarith,(inside i (Finset.mem_insert_of_mem hi)).2⟩)
    have left : mean F (a+b) ≤ ∫ x in l..((a:ℝ)+b+1/2), F x := by
      rw [mean_eq]
      exact integral_mono_interval hs (by linarith) le_rfl
        (Filter.Eventually.of_forall fun x => hp x) (hc.intervalIntegrable _ _)
    rw [Finset.sum_insert hx]
    refine le_trans (add_le_add left right) ?_
    rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

theorem cost_twice {F : ℝ → ℝ} (hc : Continuous F) (hp : ∀ x, 0 ≤ F x)
    (b : ℝ) (S : Finset ℤ) {l r : ℝ} (lr : l ≤ r)
    (inside : ∀ i ∈ S, l ≤ (i:ℝ)+b-1 ∧ (i:ℝ)+b+1 ≤ r) :
    (∑ i ∈ S, mean (mean F) (i+b)) ≤ ∫ x in l..r, F x := by
  have hm := mean_cont hc
  have eq : (∑ i ∈ S, mean (mean F) (i+b)) =
      avg (fun u => ∑ i ∈ S, mean F (i+b+u)) := by
    unfold avg
    rw [intervalIntegral.integral_finset_sum (f:=fun i : ℤ => fun u => mean F (i+b+u))
      (fun i _ => (show Continuous (fun u : ℝ => mean F (i+b+u)) by fun_prop).intervalIntegrable _ _)]
    rfl
  rw [eq]
  apply avg_bounds
  · apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intro i _
    fun_prop
  intro u hu
  simp_rw [add_assoc]
  apply cost_once hc hp (b+u) S lr
  intro i hi
  obtain ⟨j,k⟩ := inside i hi
  constructor <;> linarith [hu.1,hu.2]

end
end Board.Grid
