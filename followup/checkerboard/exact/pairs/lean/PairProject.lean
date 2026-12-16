import PairMeasure

open MeasureTheory Set
namespace PairTest
noncomputable section

theorem uniform_of_test {μ : Measure Plane} (X : Plane → ℝ)
    (hi : ∀ f : ℝ → ℝ, Continuous f → Integrable (fun z => f (X z)) μ)
    (he : ∀ f : ℝ → ℝ, Continuous f →
      (∫ z, f (X z) ∂μ) = ∫ x in (0:ℝ)..1, f x) : Paired.Uniform μ X := by
  refine ⟨?_,fun f h => ⟨hi f h,he f h⟩⟩
  let F : ℝ → ℝ := fun x => max (-x) (max (x-1) 0)
  have hc : Continuous F := by unfold F; fun_prop
  have z0 : (∫ x in (0:ℝ)..1, F x) = 0 := by
    have zero : (∫ x in (0:ℝ)..1, F x) = ∫ _x in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      unfold F
      rw [max_eq_right (sub_nonpos.mpr ht.2),max_eq_right (neg_nonpos.mpr ht.1)]
    rw [zero]
    simp
  have zz := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => le_trans (le_max_right _ _) (le_max_right _ _))
    (hi F hc)).mp ((he F hc).trans z0)
  filter_upwards [zz] with z hz
  change max (-X z) (max (X z-1) 0) = 0 at hz
  have a := max_le_iff.mp hz.le
  exact ⟨neg_nonpos.mp a.1, sub_nonpos.mp (max_le_iff.mp a.2).1⟩

variable {e : Shape}

theorem first_uniform (p : Proof e) : Paired.Uniform (blend p.xs) Prod.fst := by
  apply uniform_of_test _
    (fun _ h => integrable_blend (h.comp continuous_fst) _)
  intro f hf
  let F : Values := fun ch z => if ch = .x then anti f z else 0
  have hi : (∫ z, f z.1 ∂blend p.xs) = collect p.xs F := by
    apply blend_int (show Continuous (fun z : Plane => f z.1) by fun_prop) p.good
    intro x hx
    have k (b : Bool) : side b ≠ .x := by cases b <;> decide
    simpa [bill,point,F,k] using charge hf hx.x
  rw [hi,show collect p.xs F = quota e F from p.all F]
  simpa [quota,F] using difference hf 0 1

theorem second_uniform (p : Proof e) : Paired.Uniform (blend p.xs) Prod.snd := by
  apply uniform_of_test _
    (fun _ h => integrable_blend (h.comp continuous_snd) _)
  intro f hf
  let F : Values := fun ch z => if ch = .y then anti f z else 0
  have hi : (∫ z, f z.2 ∂blend p.xs) = collect p.xs F := by
    apply blend_int (show Continuous (fun z : Plane => f z.2) by fun_prop) p.good
    intro x hx
    have k (b : Bool) : side b ≠ .y := by cases b <;> decide
    simpa [bill,point,F,k] using charge hf hx.y
  rw [hi,show collect p.xs F = quota e F from p.all F]
  simpa [quota,F] using difference hf 0 1

def diagonal (f : ℝ → ℝ) : Values
  | .x,_ => 0
  | .y,_ => 0
  | .left,z => anti f z
  | .right,z => anti f z

theorem pooled (p : Proof e) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z, f (z.1+z.2)+f (z.1-z.2) ∂blend p.xs) =
    (∫ x in e.a..e.b, f x) + (∫ x in e.c..e.d, f x) := by
  have hb : (∫ z, f (z.1+z.2)+f (z.1-z.2) ∂blend p.xs) = collect p.xs (diagonal f) := by
    apply blend_int (show Continuous (fun z : Plane => f (z.1+z.2)+f (z.1-z.2)) by fun_prop) p.good
    intro x hx
    have hc (u v : ℝ) : Continuous (fun t => f (line u v t)) := by unfold line; fun_prop
    have k (b : Bool) (z : ℝ) : diagonal f (side b) z = anti f z := by
      cases b <;> rfl
    have s (t : ℝ) : (point x t).1+(point x t).2 = line (x.x+x.y) (x.X+x.Y) t := by
      simp only [point,line];ring
    have d (t : ℝ) : (point x t).1-(point x t).2 = line (x.x-x.y) (x.X-x.Y) t := by
      simp only [point,line];ring
    simp_rw [s,d]
    rw [intervalIntegral.integral_add ((hc _ _).intervalIntegrable _ _)
      ((hc _ _).intervalIntegrable _ _),mul_add,charge hf hx.s,charge hf hx.d]
    simp only [bill,k]
    simp [diagonal]
  rw [hb,show collect p.xs _ = _ from p.all (diagonal f)]
  simp [quota,diagonal,difference hf]

theorem actual (p : Proof e) (h : e.a < e.b ∧ e.b < e.c ∧ e.c < e.d) :
    Paired.Law (blend p.xs) Prod.fst Prod.snd e.a e.b e.c e.d := by
  refine ⟨h.1,h.2.1,h.2.2,first_uniform p,second_uniform p,?_⟩
  intro f hf
  exact ⟨integrable_blend (by fun_prop) _,pooled p f hf⟩

end
end PairTest
