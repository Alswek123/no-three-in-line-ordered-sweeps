import LineTest
import Field
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Soundness of the signed endpoint test, for arbitrary continuous observables.
No moment determinacy or triangle decomposition is needed. -/

open MeasureTheory intervalIntegral
namespace Board.Lines
noncomputable section
variable (r : Root)

def atPoint (x : Z) : ℝ := ev r x / 90
def edgeMass (D : Int) (e : Link) : ℝ := ev r e.mass / D
def along (a b t : ℝ) : ℝ := (b-a)*t+a
def sample (v : View) (e : Link) (t : ℝ) : ℝ :=
  along (atPoint r (v.coord e.a)) (atPoint r (v.coord e.b)) t

def bill (D : Int) (es : List Link) (v : View) (f : ℝ → ℝ) : ℝ :=
  (es.map fun e => edgeMass r D e * (∫ t in (0:ℝ)..1, f (sample r v e t))).sum

def prim (f : ℝ → ℝ) (z : ℝ) := ∫ x in (0:ℝ)..z, f x
theorem prim_sub {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    prim f b - prim f a = ∫ t in a..b, f t := by
  have h := integral_add_adjacent_intervals (a:=0) (b:=a) (c:=b)
    (μ:=volume) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  unfold prim
  linarith

theorem signed_span {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    (b-a) * (∫ t in (0:ℝ)..1, f (along a b t)) = prim f b - prim f a := by
  by_cases hb : b-a = 0
  · rw [sub_eq_zero.mp hb,sub_self,zero_mul,sub_self]
  unfold along
  rw [integral_comp_mul_add f hb,smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel,
      prim_sub hf,← mul_assoc,mul_inv_cancel₀ hb,one_mul]

def pay (g : ℝ → ℝ) : Bag → ℝ
  | [] => 0
  | u :: us => ev r u.wt * g (atPoint r u.knot) + pay g us

theorem put_pay (g : ℝ → ℝ) (a : Term) (xs : Bag) :
    pay r g (put a xs) = ev r a.wt * g (atPoint r a.knot) + pay r g xs := by
  induction xs with
  | nil => simp [put,pay]
  | cons b bs ih =>
    rw [put]
    split_ifs with h
    · simp only [pay,ev_plus,h.2]
      ring
    · simp only [pay,ih]
      ring

theorem merge_pay (g : ℝ → ℝ) (xs ys : Bag) :
    pay r g (merge xs ys) = pay r g xs + pay r g ys := by
  induction xs with
  | nil => simp [merge,pay]
  | cons a as ih =>
    change pay r g (put a (merge as ys)) = _
    rw [put_pay,ih,pay,add_assoc]

theorem empty_pay (g : ℝ → ℝ) (b : Bag) (hb : empty b = true) : pay r g b = 0 := by
  induction b with
  | nil => rfl
  | cons a as ih =>
    have h : (a.tag ≠ 0 ∧ a.wt = Z.of 0) ∧ empty as = true := by
      simpa [empty] using hb
    simp [pay,h.1.2,ih h.2]

theorem moves_pay {f : ℝ → ℝ} (hf : Continuous f) (v : View) (e : Link)
    (he : exactFlux v e) :
    pay r (prim f) (moves v e) = ev r e.mass * (∫ t in (0:ℝ)..1, f (sample r v e t)) := by
  have mult := congrArg (ev r) he
  simp only [ev_mul,ev_sub,ev_of,Int.cast_ofNat] at mult
  have h : ev r e.mass = ev r (v.flux e) *
      (atPoint r (v.coord e.b) - atPoint r (v.coord e.a)) := by
    unfold atPoint
    linear_combination -mult / 90
  simp only [moves,pay,ev_neg,sample]
  rw [h,mul_assoc,signed_span hf]
  ring

theorem run_pay {f : ℝ → ℝ} (hf : Continuous f) (v : View) (es : List Link) (b : Bag)
    {D : Int} (hd : 0 < D) (he : ∀ e ∈ es, exactFlux v e) :
    pay r (prim f) (run v es b) = D * bill r D es v f + pay r (prim f) b := by
  have hn : (D:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  induction es with
  | nil => simp [run,bill]
  | cons e es ih =>
    rw [run,merge_pay,moves_pay r hf v e (he e (by simp)),
      ih (fun j h => he j (List.mem_cons_of_mem _ h))]
    simp only [bill, List.map_cons, List.sum_cons,edgeMass]
    rw [mul_add,← mul_assoc, mul_div_cancel₀ _ hn]
    ring

theorem target_pay {f : ℝ → ℝ} (hf : Continuous f) (d : Int) (l u : Z) :
    pay r (prim f) (target d l u) = -(d:ℝ) *
        (∫ x in atPoint r l..atPoint r u, f x) := by
  rw [← prim_sub hf]
  simp only [target,leaf,List.cons_append,List.nil_append,pay,ev_of,Int.cast_neg]
  ring

end
end Board.Lines
