import Diamond
import Mathlib.MeasureTheory.Measure.Sub

namespace Board
noncomputable section
open MeasureTheory Set Filter

/-- Length with unit density on [-1,1]. -/
def capacity : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)

def addLine (p : ℝ × ℝ) := p.1+p.2
def subLine (p : ℝ × ℝ) := p.1-p.2

structure DiamondPacking (μ : Measure (ℝ × ℝ)) : Prop where
  inside : ∀ᵐ p ∂μ, |p.1| + |p.2| ≤ 1
  first : μ.map Prod.fst ≤ capacity
  last : μ.map Prod.snd ≤ capacity
  plus : μ.map addLine ≤ capacity
  minus : μ.map subLine ≤ capacity

def paid (μ : Measure (ℝ × ℝ)) (F : (ℝ × ℝ) → ℝ) (P : ℝ → ℝ) :=
  ∫ p, P (F p) ∂μ

def fills (μ : Measure (ℝ × ℝ)) (F : (ℝ × ℝ) → ℝ) (s : Set ℝ) :=
  (μ.map F).restrict s = capacity.restrict s

theorem capacity_integral {P : ℝ → ℝ} (hp : Continuous P) :
    Integrable P capacity ∧ (∫ t, P t ∂capacity) = toll P := by
  refine ⟨hp.integrableOn_Icc,?_⟩
  unfold toll capacity
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),integral_Icc_eq_integral_Ioc]

theorem line_budget {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {F : (ℝ × ℝ) → ℝ} {P : ℝ → ℝ}
    (hf : Continuous F) (bound : μ.map F ≤ capacity)
    (hp : Continuous P) (pos : ∀ t, 0 ≤ P t) :
    Integrable (fun p => P (F p)) μ ∧ paid μ F P ≤ toll P ∧
    (paid μ F P = toll P → fills μ F {t | 0 < P t}) := by
  obtain ⟨g,v⟩ := capacity_integral hp
  have f := hf.measurable.aemeasurable (μ := μ)
  have m := hp.aestronglyMeasurable (μ := μ.map F)
  have i := g.mono_measure bound
  have e : paid μ F P = ∫ t, P t ∂(μ.map F) := (integral_map f m).symm
  refine ⟨(integrable_map_measure m f).mp i,?_,?_⟩
  · rw [e,← v]
    exact integral_mono_measure bound (Eventually.of_forall pos) g
  intro full
  let δ := capacity - μ.map F
  have a : δ + μ.map F = capacity := Measure.sub_add_cancel_of_le bound
  have j : Integrable P δ := g.mono_measure Measure.sub_le
  have w : (∫ t, P t ∂δ) = 0 := by
    have z := integral_add_measure j i
    rw [a,v,← e,full] at z
    linarith only [z]
  have van := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall pos) j).mp w
  have q : δ.restrict {t | 0 < P t} = 0 := by
    rw [Measure.restrict_eq_zero]
    apply measure_mono_null _ (ae_iff.mp van)
    intro t ht
    exact ne_of_gt ht
  unfold fills
  rw [← a, Measure.restrict_add,q,zero_add]

namespace Profile
variable (u : Profile)

theorem a_cont : Continuous u.A := by
  unfold A expandFee
  exact (u.contQ.comp (show Continuous (fun x : ℝ => 1-|x|) by fun_prop)).div_const _

theorem d_cont : Continuous u.D := by
  unfold D expandFee
  exact (u.contP.comp (show Continuous (fun x : ℝ => 1-|x|) by fun_prop)).div_const _

theorem a_pos (t : ℝ) : 0 ≤ u.A t := div_nonneg (u.posQ _) u.posTarget.le

theorem d_pos (t : ℝ) : 0 ≤ u.D t := div_nonneg (u.posP _) u.posTarget.le

theorem price_sum {v : Profile} {r : Root} (ex : v.Exact r) :
    toll v.A + toll v.A + toll v.D + toll v.D = alpha r := by
  unfold A D
  rw [expand_cost (v.contQ.div_const _),expand_cost (v.contP.div_const _)]
  have cost := ex.mass
  unfold prim at *
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div]
  field_simp [v.posTarget.ne']
  linarith only [cost]

/-- Exactly the positive-price strips, in signed diamond coordinates. -/
theorem active_D (t : ℝ) : 0 < u.D t ↔ |t| < 1-u.p := by
  change 0 < u.priceP (1-|t|) / u.target ↔ _
  rw [lt_div_iff₀ u.posTarget,zero_mul]
  rcases le_total (1-|t|) u.c with h|h
  · rw [u.left _ h,u.lp]
    have b : 0 < 2*u.l-(1-|t|)-u.p := by unfold c at h; linarith only [h,u.bl.1,u.bp.2,u.bh.1]
    rw [lt_max_iff,mul_pos_iff_of_pos_right b]
    constructor
    · rintro (w|w) <;> linarith
    exact fun a => .inr (by linarith)
  have pc : u.p < u.c := by unfold c; linarith only [u.bp.2,u.bh.2]
  refine iff_of_true ?_ (by linarith only [h,pc])
  rcases le_total (1-|t|) u.d with a|a
  · rw [u.middleP _ h a]
    exact add_pos_of_pos_of_nonneg u.posBase (mul_nonneg (sub_nonneg.mpr u.pl.le) (sub_nonneg.mpr h))
  apply lt_of_lt_of_le _ (u.low_right _)
  rw [u.rp]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg u.posBase (mul_nonneg (sub_nonneg.mpr u.pl.le) (sub_nonneg.mpr u.cd)))
    (mul_nonneg (sub_nonneg.mpr a) (by linarith only [a,abs_nonneg t]))

theorem active_A (t : ℝ) : 0 < u.A t ↔ 1-u.g < |t| := by
  change 0 < u.priceQ (1-|t|) / u.target ↔ _
  rw [lt_div_iff₀ u.posTarget,zero_mul]
  rcases lt_or_ge (1-|t|) u.g with a|a
  · refine iff_of_true ?_ (by linarith only [a])
    apply lt_of_lt_of_le _ (u.raw_le _ (by linarith only [a,u.bl.1,u.bg.2]))
    rw [u.rq]
    exact div_pos (mul_pos (sub_pos.mpr a) (by linarith only [a,u.bl.1,u.bg.2])) (by norm_num)
  rw [u.q_zero _ a]
  exact iff_of_false (lt_irrefl _) (by linarith only [a])

end Profile
end
end Board
