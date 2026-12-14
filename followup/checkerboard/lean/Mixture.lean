import Uniqueness

open MeasureTheory intervalIntegral
namespace Board
noncomputable section

def fiber (a b c : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  ∫ x in (0:ℝ)..s, 6*x*f (line a b c s x / 90)

def simplex (a b c : ℝ) (f : ℝ → ℝ) := ∫ s in (0:ℝ)..1, fiber a b c f s

theorem fiber_cont (a b c : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fiber a b c f) := by
  unfold fiber
  apply continuous_parametric_intervalIntegral_of_continuous _ continuous_id
  unfold Function.uncurry line
  fun_prop

def valid (x : ℝ) : Prop := -180 ≤ x ∧ x ≤ 180

theorem line_range {a b c : ℝ} (ha : valid a) (hb : valid b) (hc : valid c)
    {s x : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) s) :
    line a b c s x / 90 ∈ Set.Icc (-2:ℝ) 2 := by
  have hx0 := hx.1
  have hy0 := sub_nonneg.mpr hx.2
  have hz0 := sub_nonneg.mpr hs.2
  unfold line
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.1 hx0,
      mul_le_mul_of_nonneg_left hb.1 hy0,mul_le_mul_of_nonneg_left hc.1 hz0]
  · linarith only [mul_le_mul_of_nonneg_left ha.2 hx0,
      mul_le_mul_of_nonneg_left hb.2 hy0,mul_le_mul_of_nonneg_left hc.2 hz0]

theorem simplex_pos {a b c : ℝ} (ha : valid a) (hb : valid b) (hc : valid c) :
    Positive (simplex a b c) where
  plus f g hf hg := by
    change ℝ → ℝ at f g
    unfold simplex
    rw [← intervalIntegral.integral_add ((fiber_cont _ _ _ _ hf).intervalIntegrable _ _)
          ((fiber_cont _ _ _ _ hg).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [fiber]
    simp only [mul_add]
    apply intervalIntegral.integral_add <;> apply Continuous.intervalIntegrable <;>
      unfold line <;> fun_prop
  times k f _ := by
    unfold simplex
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [fiber]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp
    ring
  mono f g hf hg h := by
    change ℝ → ℝ at f g
    apply intervalIntegral.integral_mono_on zero_le_one
      ((fiber_cont _ _ _ _ hf).intervalIntegrable _ _) ((fiber_cont _ _ _ _ hg).intervalIntegrable _ _)
    intro s hs
    unfold fiber
    apply intervalIntegral.integral_mono_on hs.1
    · apply Continuous.intervalIntegrable; unfold line; fun_prop
    · apply Continuous.intervalIntegrable; unfold line; fun_prop
    intro x hx
    apply mul_le_mul_of_nonneg_left (h _ (line_range ha hb hc hs hx))
    exact mul_nonneg (by norm_num) hx.1

variable (r : Root)
def triangle (f : Vertex → Z) (u : Atom) :=
  simplex (ev r (f u.a)) (ev r (f u.b)) (ev r (f u.c))

def combine (f : Vertex → Z) (xs : List Atom) (g : Obs) :=
  (xs.map (fun u => prob r u * triangle r f u g)).sum

def mixture (f : Vertex → Z) := combine r f atoms

theorem mix_mom (f : Vertex → Z) (n : ℕ) :
    mixture r f (fun x => x^n) = moment r n f := by
  unfold mixture combine moment
  simp only [triangle,simplex,fiber,simplex_formula]
  rfl

theorem mix_pos (f : Vertex → Z)
    (hf : ∀ p, vertexRange r p → valid (ev r (f p))) : Positive (mixture r f) := by
  have go (xs : List Atom) (h : ∀ u ∈ xs, u ∈ atoms) : Positive (combine r f xs) := by
    induction xs with
    | nil =>
      change Positive (fun _ => 0)
      constructor <;> intros <;> simp
    | cons u xs ih =>
      have hu := h u (List.mem_cons_self ..)
      obtain ⟨ha,hb,hc⟩ := in_square r u hu
      have one := (simplex_pos (hf _ ha) (hf _ hb) (hf _ hc)).mul (probability_pos r u hu).le
      have rest := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
      simpa only [combine,List.map_cons,List.sum_cons,triangle] using one.sum rest
  exact go atoms (fun _ hx => hx)

theorem main_axis (f : Vertex → Z)
    (hf : ∀ p, vertexRange r p → valid (ev r (f p)))
    (hf' : empty (accumulate (proj f) atoms (axial unitMass)) = true)
    (g : Obs) (hg : Continuous g) :
    mixture r f g = ∫ x in (0:ℝ)..1, g x := by
  refine law_eq (mix_pos r f hf) (span_pos (l:=0) (h:=1) (by norm_num)
    (by norm_num) (by norm_num)) ?_ ?_ g hg
  · intro n
    rw [mix_mom,axis_moment r n f hf']
    unfold span
    rw [integral_pow]
    norm_num
  · norm_num [span]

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

theorem continuous_projections (f : ℝ → ℝ) (hf : Continuous f) :
    mixture r Vertex.u f = (∫ x in (0:ℝ)..1, f x) ∧
    mixture r Vertex.v f = (∫ x in (0:ℝ)..1, f x) ∧
    mixture r posDiag f + mixture r negDiag f =
      (∫ x in (-A r)..(-gap r), f x) + (∫ x in gap r..G r, f x) := by
  have bounds (p : Vertex) (h : vertexRange r p) :
      valid (ev r p.u) ∧ valid (ev r p.v) ∧
      valid (ev r (posDiag p)) ∧ valid (ev r (negDiag p)) := by
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := h
    simp only [valid,posDiag,negDiag,ev_plus,ev_sub]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  refine ⟨main_axis r _ (fun p h => (bounds p h).1) axisXOK f hf,
    main_axis r _ (fun p h => (bounds p h).2.1) axisYOK f hf,?_⟩
  obtain ⟨a,b,c,d,e⟩ := coeffs r
  have h1 := span_pos (l:= -A r) (h:= -gap r) (by linarith) (by linarith) (by linarith)
  have h2 := span_pos (l:=gap r) (h:=G r) (by linarith) (by linarith) (by linarith)
  refine law_eq ((mix_pos r posDiag (fun p h => (bounds p h).2.2.1)).sum
    (mix_pos r negDiag (fun p h => (bounds p h).2.2.2))) (h1.sum h2) ?_ ?_ f hf
  · intro n
    dsimp only [span]
    rw [mix_mom,mix_mom,diagonal_moment,integral_pow,integral_pow]
    rfl
  · simp [span]
    unfold A gap G
    ring_nf
    norm_num

#print axioms Board.continuous_projections

end
end Board
