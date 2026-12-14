import Window

open MeasureTheory intervalIntegral Set
namespace Board.Grid
noncomputable section

def near (x : ℝ) : ℤ := ⌊x+1/2⌋

theorem meas_near : Measurable near := by unfold near; fun_prop

theorem near_bounds (x : ℝ) : x-1/2 < near x ∧ (near x:ℝ) ≤ x+1/2 :=
  ⟨by unfold near; linarith [Int.lt_floor_add_one (x+1/2)],Int.floor_le _⟩

/-- A finite list of nonnegative line prices, extended by zero. -/
structure Ticket where
  levels : Finset ℤ
  fee : ℤ → ℝ
  nn : ∀ i, 0 ≤ fee i
  off : ∀ i, i ∉ levels → fee i = 0

namespace Ticket
variable (T : Ticket)
def total := ∑ i ∈ T.levels, T.fee i
def step (x : ℝ) := T.fee (near x)
def atom (i : ℤ) := (Ico ((i:ℝ)-1/2) (i+1/2)).indicator (fun _ => T.fee i)

theorem bound (i : ℤ) : T.fee i ≤ T.total := by
  by_cases hi : i ∈ T.levels
  · exact Finset.single_le_sum (f:=T.fee) (fun j _ => T.nn j) hi
  rw [T.off i hi]
  exact Finset.sum_nonneg (fun j _ => T.nn j)

theorem atom_formula (x : ℝ) (i : ℤ) : T.atom i x = if near x = i then T.fee i else 0 := by
  have hi : x ∈ Ico ((i:ℝ)-1/2) (i+1/2) ↔ near x = i := by
    rw [near,Int.floor_eq_iff,mem_Ico]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  simp only [atom,indicator,hi]

theorem step_eq : T.step = fun x => ∑ i ∈ T.levels, T.atom i x := by
  ext x
  simp_rw [step,T.atom_formula]
  by_cases h : near x ∈ T.levels
  · simp [h]
  simp [h,T.off _ h]

theorem atom_int (i : ℤ) : Integrable (T.atom i) := by
  unfold atom
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const.mpr (Or.inr measure_Ico_lt_top)

theorem step_int : Integrable T.step := by
  rw [T.step_eq]
  exact integrable_finset_sum _ fun i _ => T.atom_int i

theorem step_cost : ∫ x, T.step x = T.total := by
  rw [T.step_eq,MeasureTheory.integral_finset_sum _ (fun i _ => T.atom_int i)]
  apply Finset.sum_congr rfl
  intro i _
  unfold atom
  rw [integral_indicator_const _ measurableSet_Ico,Real.volume_real_Ico,
    show (i:ℝ)+1/2-(i-1/2) = 1 by ring,max_eq_left zero_le_one,one_smul]

theorem band : Band T.step T.total where
  meas := (measurable_of_countable T.fee).comp meas_near
  nn x := T.nn _
  bd x := T.bound _
  cost a b hab := by
    rw [intervalIntegral.integral_of_le hab,← T.step_cost]
    exact setIntegral_le_integral T.step_int
      (Filter.Eventually.of_forall (fun x => T.nn (near x)))

def price (c x : ℝ) := smooth c (smooth 1 T.step) x

theorem price_band {c : ℝ} (hc : c ≠ 0) : Band (T.price c) T.total :=
  (T.band.blur one_ne_zero).blur hc

theorem price_cont {c : ℝ} (hc : c ≠ 0) : Continuous (T.price c) :=
  smooth_cont (T.band.blur one_ne_zero).local_int hc

end Ticket
end
end Board.Grid
