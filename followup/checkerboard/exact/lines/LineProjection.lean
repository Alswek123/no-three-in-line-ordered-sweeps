import LineIntegral
import LineData

/-! Projection identities of the 21 links. The statements use real integrals.
S and T are the sum and difference of the same two coordinates at each t. -/
open MeasureTheory intervalIntegral
namespace Board
noncomputable section

def A (r : Root) := (30 + 45*r.t + 5*r.t^2)/90
def G (r : Root) := (150 - 15*r.t - 5*r.t^2)/90
def gap (r : Root) := r.t/6

variable (r : Root)
theorem coeffs :
    0 < gap r ∧ gap r < A r ∧ A r < 1 ∧ 1 < G r ∧ G r < 2 := by
  have a := r.lo
  have b := r.hi
  norm_num [B,H,L] at a b
  have i : 0 ≤ r.t := by linarith
  have j : r.t ≤ 1 := by linarith
  have k : r.t^2 ≤ 1 := pow_le_one₀ i j
  unfold A gap G
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith

namespace Lines

theorem valid_link (e : Link) (he : e ∈ links) : admissible e :=
  of_decide_eq_true ((List.all_eq_true.mp certified.valid) e he)

theorem mass_pos (e : Link) (he : e ∈ links) : 0 < edgeMass r scale e :=
  div_pos (ev_pos r _ (valid_link e he).1) (by exact_mod_cast certified.den)

theorem unit_mass : (links.map (edgeMass r scale)).sum = 1 := by
  have aux (es : List Link) : (es.map (edgeMass r scale)).sum = ev r (tally es) / scale := by
    induction es with
    | nil => simp [tally]
    | cons e es ih => simp only [tally, List.map_cons,List.sum_cons,ih,edgeMass,ev_plus,add_div]
  have hn : (scale:ℝ) ≠ 0 := by exact_mod_cast certified.den.ne'
  rw [aux, certified.one, ev_of, div_self hn]

theorem sum_coord (e : Link) (t : ℝ) :
    sample r S e t = sample r X e t + sample r Y e t := by
  simp only [sample,along,S,X,Y,atPoint,ev_plus]
  ring

theorem diff_coord (e : Link) (t : ℝ) :
    sample r T e t = sample r X e t - sample r Y e t := by
  simp only [sample,along,T,X,Y,atPoint,ev_sub]
  ring

theorem endpoint_id :
    atPoint r l₁ = -A r ∧ atPoint r r₁ = -gap r ∧
    atPoint r l₂ = gap r ∧ atPoint r r₂ = G r := by
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [atPoint,l₁,r₁,l₂,r₂,ev,A,gap,G] <;> ring

theorem axis {f : ℝ → ℝ} (hf : Continuous f) (v : View)
    (he : ∀ e ∈ links, exactFlux v e)
    (hb : empty (run v links (axial scale)) = true) :
    bill r scale links v f = (∫ x in (0:ℝ)..1, f x) := by
  have h := empty_pay r (prim f) _ hb
  rw [run_pay r hf _ _ _ certified.den he,axial,target_pay r hf,
    show atPoint r (Z.of 0) = 0 by simp [atPoint],
    show atPoint r (Z.of 90) = 1 by norm_num [atPoint]] at h
  apply mul_left_cancel₀ (show (scale:ℝ) ≠ 0 by exact_mod_cast certified.den.ne')
  linarith only [h]

theorem pay_append (g : ℝ → ℝ) (xs ys : Bag) :
    pay r g (xs ++ ys) = pay r g xs + pay r g ys := by
  induction xs with
  | nil => simp [pay]
  | cons a as ih => simp only [List.cons_append,pay,ih,add_assoc]

def mixture := bill r scale links

theorem continuous_projections (f : ℝ → ℝ) (hf : Continuous f) :
    mixture r X f = (∫ x in (0:ℝ)..1, f x) ∧
    mixture r Y f = (∫ x in (0:ℝ)..1, f x) ∧
    mixture r S f + mixture r T f =
      (∫ x in (-A r)..(-gap r), f x) + (∫ x in gap r..G r, f x) := by
  refine ⟨axis r hf X (fun e h => (valid_link e h).2.2.2.1) certified.first,
    axis r hf Y (fun e h => (valid_link e h).2.2.2.2.1) certified.second, ?_⟩
  have h := empty_pay r (prim f) _ certified.both
  obtain ⟨ha,hb,hc,hd⟩ := endpoint_id r
  rw [run_pay r hf S _ _ certified.den (fun e h => (valid_link e h).2.2.2.2.2.1),
    run_pay r hf T _ _ certified.den (fun e h => (valid_link e h).2.2.2.2.2.2),
    pooled,pay_append,target_pay r hf,target_pay r hf,ha,hb,hc,hd] at h
  unfold mixture
  apply mul_left_cancel₀ (show (scale:ℝ) ≠ 0 by exact_mod_cast certified.den.ne')
  linarith only [h]

#print axioms Board.Lines.continuous_projections
end Lines
end
end Board
