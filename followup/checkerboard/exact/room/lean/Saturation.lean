import Capacities

namespace Board
noncomputable section
open MeasureTheory Set Filter

namespace Profile

def rotate (p : ℝ × ℝ) : ℝ × ℝ := (p.1+p.2,p.1-p.2)

theorem rotate_dist (x y : ℝ × ℝ) :
    dist (rotate x) (rotate y) = |x.1-y.1|+|x.2-y.2| := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  change max |x.1+x.2-(y.1+y.2)| |x.1-x.2-(y.1-y.2)| = _
  rcases le_total y.1 x.1 with a|a <;> rcases le_total y.2 x.2 with b|b
  · rw [abs_of_nonneg (sub_nonneg.mpr a),abs_of_nonneg (sub_nonneg.mpr b),
        abs_of_nonneg (show 0 ≤ x.1+x.2-(y.1+y.2) by linarith),
        max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr a),abs_of_nonpos (sub_nonpos.mpr b),
        abs_of_nonneg (show 0 ≤ x.1-x.2-(y.1-y.2) by linarith),
        max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr a),abs_of_nonneg (sub_nonneg.mpr b),
        abs_of_nonpos (show x.1-x.2-(y.1-y.2) ≤ 0 by linarith),
        max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr a),abs_of_nonpos (sub_nonpos.mpr b),
      abs_of_nonpos (show x.1+x.2-(y.1+y.2) ≤ 0 by linarith),
      max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
  ring

variable (u : Profile)

def activeSet := {p : ℝ × ℝ | |p.1|+|p.2| ≤ 1 ∧ u.contacts p.1 p.2}

/-- Distance in the one-norm, via the product sup metric after rotation. -/
def errorDist (p : ℝ × ℝ) := Metric.infDist (rotate p) (rotate '' u.activeSet)

def slack (p : ℝ × ℝ) := u.bill p.1 p.2 - 1

structure Saturated (μ : Measure (ℝ × ℝ)) : Prop where
  support : ∀ᵐ p ∂μ, p ∈ u.activeSet
  fullR : fills μ Prod.fst {t | |t| < 1-u.p}
  fullS : fills μ Prod.snd {t | |t| < 1-u.p}
  fullT : fills μ addLine {t | 1-u.g < |t|}
  fullD : fills μ subLine {t | 1-u.g < |t|}

theorem slack_nonneg (bal : u.balanced) {p : ℝ × ℝ} (h : |p.1|+|p.2| ≤ 1) : 0 ≤ u.slack p := by
  obtain ⟨a,b,c⟩ := fold_diamond h
  unfold slack
  rw [sub_nonneg,bill_fold,le_div_iff₀ u.posTarget,one_mul]
  exact u.cover bal _ _ a b

theorem L1_error (bal : u.balanced) (nu : u.Tight) {p : ℝ × ℝ} (h : |p.1|+|p.2| ≤ 1) :
    u.errorDist p ≤ 1000*u.slack p := by
  obtain ⟨r,s,inside,ok,t⟩ := u.contact_distance bal nu p.1 p.2 h
  have a : rotate (r,s) ∈ rotate '' u.activeSet := ⟨(r,s),⟨inside,ok⟩,rfl⟩
  apply le_trans (Metric.infDist_le_dist_of_mem a)
  rw [dist_comm,rotate_dist]
  exact t

theorem integrate_error (bal : u.balanced) (nu : u.Tight)
    {μ : Measure (ℝ × ℝ)} (h : DiamondPacking μ) (i : Integrable u.slack μ) :
    Integrable u.errorDist μ ∧ (∫ p, u.errorDist p ∂μ) ≤ 1000*(∫ p, u.slack p ∂μ) := by
  have c : Continuous u.errorDist := (Metric.continuous_infDist_pt _).comp
    (show Continuous rotate by unfold rotate; fun_prop)
  have b : ∀ᵐ p ∂μ, u.errorDist p ≤ 1000*u.slack p :=
    h.inside.mono fun _ hp => u.L1_error bal nu hp
  have j := i.const_mul (1000:ℝ)
  have k : Integrable u.errorDist μ := by
    apply j.mono' c.aestronglyMeasurable
    filter_upwards [b] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ u.errorDist p from Metric.infDist_nonneg)]
    exact hp
  exact ⟨k,by rw [← integral_const_mul];exact integral_mono_ae k j b⟩

/-- Every optimizer has all four saturated marginals and lies on the two contacts. -/
theorem mass_bound {v : Profile} {r : Root} (ex : v.Exact r)
    {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] (h : DiamondPacking μ) :
    μ.real univ ≤ alpha r ∧ Integrable v.errorDist μ ∧
    (∫ p, v.errorDist p ∂μ) ≤ 1000*(alpha r - μ.real univ) ∧
    (μ.real univ = alpha r → v.Saturated μ) := by
  obtain ⟨i1,b1,s1⟩ := line_budget (show Continuous addLine by unfold addLine;fun_prop)
    h.plus v.a_cont v.a_pos
  obtain ⟨i2,b2,s2⟩ := line_budget (show Continuous subLine by unfold subLine;fun_prop)
    h.minus v.a_cont v.a_pos
  obtain ⟨i3,b3,s3⟩ := line_budget continuous_fst h.first v.d_cont v.d_pos
  obtain ⟨i4,b4,s4⟩ := line_budget continuous_snd h.last v.d_cont v.d_pos
  have j := (((i1.add'' i2).add'' i3).add'' i4).sub (integrable_const (μ := μ) (1:ℝ))
  have i : Integrable v.slack μ := j
  have lo : 0 ≤ᶠ[ae μ] v.slack := h.inside.mono fun _ hp => v.slack_nonneg ex.bal hp
  have small := integral_nonneg_of_ae lo
  have amount : (∫ p, v.slack p ∂μ) = paid μ addLine v.A + paid μ subLine v.A +
      paid μ Prod.fst v.D + paid μ Prod.snd v.D - μ.real univ := by
    change (∫ p, v.A (addLine p) + v.A (subLine p) + v.D p.1 + v.D p.2 - 1 ∂μ) = _
    rw [integral_sub (((i1.add'' i2).add'' i3).add'' i4) (integrable_const _),
        integral_add ((i1.add'' i2).add'' i3) i4, integral_add (i1.add'' i2) i3, integral_add i1 i2,
        integral_const,smul_eq_mul,mul_one]
    rfl
  have total := price_sum ex
  have upper : (∫ p, v.slack p ∂μ) ≤ alpha r - μ.real univ := by
    linarith only [amount,b1,b2,b3,b4,total]
  obtain ⟨j',e⟩ := v.integrate_error ex.bal ex.tight h i
  refine ⟨by linarith only [small,upper],j',by linarith only [e,upper],?_⟩
  intro equal
  have z := (integral_eq_zero_iff_of_nonneg_ae lo i).mp (by linarith only [upper,small,equal])
  have E : {t | 0 < v.D t} = {t | |t| < 1-v.p} := Set.ext (fun _ => v.active_D _)
  have F : {t | 0 < v.A t} = {t | 1-v.g < |t|} := Set.ext (fun _ => v.active_A _)
  rw [E] at s3 s4
  rw [F] at s1 s2
  refine ⟨?_,s3 ?_,s4 ?_,s1 ?_,s2 ?_⟩
  · filter_upwards [h.inside,z] with p hp hz
    change v.bill p.1 p.2 - 1 = 0 at hz
    exact ⟨hp,(v.contact_iff ex.bal ex.tight hp).mp (sub_eq_zero.mp hz)⟩
  all_goals linarith only [small,amount,b1,b2,b3,b4,total,equal]

end Profile
end
end Board
