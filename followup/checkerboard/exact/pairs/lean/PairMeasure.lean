import PairLaws
import PairedLaw

/-! Turn a list of segments into an actual probability measure on the plane. -/
open MeasureTheory Set
namespace PairTest
noncomputable section

abbrev Plane := ℝ × ℝ
def line (x y t : ℝ) := (y-x)*t+x
def point (x : Stick) (t : ℝ) : Plane := (line x.x x.X t,line x.y x.Y t)
theorem point_cont (x : Stick) : Continuous (point x) := by unfold point line; fun_prop

def unit : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
def single (x : Stick) : Measure Plane := ENNReal.ofReal x.w • unit.map (point x)
def blend : List Stick → Measure Plane
  | [] => 0
  | x::xs => single x + blend xs

theorem one_size (x : Stick) : single x univ = ENNReal.ofReal x.w := by
  rw [single,Measure.smul_apply,Measure.map_apply (point_cont x).measurable MeasurableSet.univ,
    preimage_univ,unit,Measure.restrict_apply_univ,Real.volume_Ioc]
  simp

theorem total_nonneg {xs : List Stick} (h : sound xs) : 0 ≤ (xs.map Stick.w).sum :=
  List.sum_nonneg fun y hy => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact (h p hp).pos

theorem size_eq {xs : List Stick} (h : sound xs) :
    blend xs univ = ENNReal.ofReal (xs.map Stick.w).sum := by
  induction xs with
  | nil => simp [blend]
  | cons x xs ih =>
    have k : sound xs := fun y hy => h _ (List.mem_cons_of_mem _ hy)
    simp only [blend,List.map_cons,List.sum_cons,Measure.add_apply,one_size,ih k,
      ENNReal.ofReal_add (h x (by simp)).pos (total_nonneg k)]

theorem probability {e : Shape} (p : Proof e) : IsProbabilityMeasure (blend p.xs) :=
  ⟨by rw [size_eq p.good,p.mass,ENNReal.ofReal_one]⟩

theorem integrable_one {f : Plane → ℝ} (h : Continuous f) (x : Stick) :
    Integrable f (single x) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [integrable_map_measure h.aestronglyMeasurable (point_cont x).aemeasurable]
  exact (h.comp (point_cont x)).integrableOn_Ioc

theorem integrable_blend {f : Plane → ℝ} (h : Continuous f) (xs : List Stick) :
    Integrable f (blend xs) := by
  induction xs with
  | nil => exact integrable_zero_measure
  | cons x xs ih => exact (integrable_one h x).add_measure ih

theorem one_int {f : Plane → ℝ} (h : Continuous f) (x : Stick) (hx : Balanced x) :
    (∫ z, f z ∂single x) = x.w * (∫ t in (0:ℝ)..1, f (point x t)) := by
  rw [single,integral_smul_measure,ENNReal.toReal_ofReal hx.pos,smul_eq_mul,
    integral_map (point_cont x).aemeasurable h.aestronglyMeasurable,
    intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem blend_int {f : Plane → ℝ} (h : Continuous f) {xs : List Stick} (hs : sound xs)
    {j : Stick → ℝ} (hj : ∀ x, Balanced x → x.w * (∫ t in (0:ℝ)..1, f (point x t)) = j x) :
    (∫ z, f z ∂blend xs) = (xs.map j).sum := by
  induction xs with
  | nil => simp [blend]
  | cons x xs ih =>
    have a := hs x (by simp)
    have b : sound xs := fun y hy => hs _ (List.mem_cons_of_mem _ hy)
    rw [blend,integral_add_measure (integrable_one h x) (integrable_blend h xs),
      one_int h x a,hj _ a,ih b,List.map_cons,List.sum_cons]

def anti (f : ℝ → ℝ) (v : ℝ) := -(∫ t in (0:ℝ)..v, f t)

theorem difference {f : ℝ → ℝ} (h : Continuous f) (a b : ℝ) :
    anti f a - anti f b = ∫ t in a..b, f t := by
  have adj := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=a) (c:=b)
    (μ:=volume) (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)
  unfold anti
  linarith

theorem charge {f : ℝ → ℝ} (hf : Continuous f) {a b m j : ℝ} (h : (b-a)*j=m) :
    m*(∫ t in (0:ℝ)..1, f (line a b t)) = (anti f a - anti f b)*j := by
  rw [← h,difference hf]
  by_cases hn : b-a = 0
  · simp [sub_eq_zero.mp hn]
  unfold line
  rw [intervalIntegral.integral_comp_mul_add f hn,smul_eq_mul,mul_zero,zero_add,mul_one,
    sub_add_cancel]
  field_simp
  ring

end
end PairTest
