import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
A compact packing problem with an arbitrary finite number of line families.
The cone consists of inequalities valid for a positive functional of the
prescribed mass.  No discretisation or optimal-price hypothesis is needed.
-/
open MeasureTheory Set
namespace CompactPacking
noncomputable section
variable {I K : Type*} [Fintype I] [TopologicalSpace K]
  (F : I → K → ℝ) (ν : I → Measure ℝ) (M : ℝ)

structure Valid (P : I → ℝ → ℝ) : Prop where
  cont : ∀ i, Continuous (P i)
  pos : ∀ i t, 0 ≤ P i t
  int : ∀ i, Integrable (P i) (ν i)

def cost (P : I → ℝ → ℝ) := ∑ i, ∫ t, P i t ∂(ν i)
def load (P : I → ℝ → ℝ) (x : K) := ∑ i, P i (F i x)

def Fair : Prop := ∀ P : I → ℝ → ℝ, Valid ν P →
  (∀ x, 1 ≤ load F P x) → M ≤ cost ν P

variable {ν} {P Q : I → ℝ → ℝ}

omit [Fintype I] in
theorem Valid.sum (p : Valid ν P) (q : Valid ν Q) : Valid ν (P+Q) :=
  ⟨fun i => (p.cont i).add (q.cont i),fun i t => add_nonneg (p.pos i t) (q.pos i t),
   fun i => (p.int i).add (q.int i)⟩

omit [Fintype I] in
theorem Valid.scale (p : Valid ν P) {a : ℝ} (ha : 0 ≤ a) : Valid ν (a • P) :=
  ⟨fun i => continuous_const.mul (p.cont i),fun i t => mul_nonneg ha (p.pos i t),
   fun i => (p.int i).const_mul a⟩

theorem sum_cost (p : Valid ν P) (q : Valid ν Q) :
    cost ν (P+Q) = cost ν P + cost ν Q := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_add (p.int i) (q.int i)

theorem scale_cost (a : ℝ) : cost ν (a • P) = a * cost ν P := by
  unfold cost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_const_mul a _

omit [TopologicalSpace K] in
theorem sum_load (x : K) : load F (P+Q) x = load F P x + load F Q x := by
  simp only [load,Pi.add_apply,Finset.sum_add_distrib]

omit [TopologicalSpace K] in
theorem scale_load (a : ℝ) (x : K) : load F (a • P) x = a * load F P x := by
  simp only [load,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem cost_nonneg (p : Valid ν P) : 0 ≤ cost ν P :=
  Finset.sum_nonneg fun i _ => integral_nonneg (p.pos i)

omit [Fintype I] in
theorem zero_valid (ν : I → Measure ℝ) : Valid ν 0 :=
  ⟨fun _ => continuous_const,fun _ _ => le_rfl, fun _ => integrable_zero _ _ _⟩

variable (ν)

/-- The second coordinate is a scalar error allowance. -/
def cone : ConvexCone ℝ (C(K,ℝ) × ℝ) where
  carrier := {z | ∃ (P : I → ℝ → ℝ) (k : ℝ), Valid ν P ∧
    (∀ x, k ≤ z.1 x + load F P x) ∧ cost ν P - k*M ≤ z.2}
  smul_mem' := by
    rintro a ha z ⟨P,k,p,h,b⟩
    refine ⟨a • P,a*k,p.scale ha.le,fun x => ?_,?_⟩
    · change a*k ≤ a*z.1 x + load F (a • P) x
      rw [scale_load,← mul_add]
      exact mul_le_mul_of_nonneg_left (h x) ha.le
    change cost ν (a • P) - a*k*M ≤ a*z.2
    rw [scale_cost]
    linarith only [mul_le_mul_of_nonneg_left b ha.le]
  add_mem' := by
    rintro z ⟨P,k,p,h,b⟩ w ⟨Q,l,q,t,c⟩
    refine ⟨P+Q,k+l,p.sum q,fun x => ?_,?_⟩
    · change k+l ≤ z.1 x + w.1 x + load F (P+Q) x
      rw [sum_load]
      linarith only [h x,t x]
    change cost ν (P+Q) - (k+l)*M ≤ z.2 + w.2
    rw [sum_cost p q]
    linarith only [b,c]

def axis (K : Type*) [TopologicalSpace K] : (C(K,ℝ) × ℝ) →ₗ.[ℝ] ℝ :=
  (LinearMap.snd ℝ C(K,ℝ) ℝ).toPMap (LinearMap.ker (LinearMap.fst ℝ C(K,ℝ) ℝ))

variable {F ν M}
omit [TopologicalSpace K] in
theorem fair_scaled (hm : 0 ≤ M) (h : Fair F ν M) (p : Valid ν P) (k : ℝ)
    (z : ∀ x, k ≤ load F P x) : k*M ≤ cost ν P := by
  rcases lt_or_ge 0 k with a|a
  · have v := h _ (p.scale (inv_pos.mpr a).le) (fun x => by
      rw [scale_load,← div_eq_inv_mul,le_div_iff₀ a,one_mul]
      exact z x)
    rw [scale_cost,← div_eq_inv_mul,le_div_iff₀ a] at v
    exact (mul_comm k M).le.trans v
  exact (mul_nonpos_of_nonpos_of_nonneg a hm).trans (cost_nonneg p)

theorem axis_nonneg (hm : 0 ≤ M) (h : Fair F ν M) (x : (axis K).domain)
    (a : (x : C(K,ℝ) × ℝ) ∈ cone F ν M) : 0 ≤ axis K x := by
  obtain ⟨P,k,p,d,b⟩ := a
  have r : x.val.1 = 0 := x.property
  have l : k*M ≤ cost ν P := fair_scaled hm h p k (fun w => by
    have f := d w
    rw [r,ContinuousMap.zero_apply,zero_add] at f
    exact f)
  change 0 ≤ x.val.2
  linarith only [b,l]

theorem axis_dense [CompactSpace K] (F : I → K → ℝ) (ν : I → Measure ℝ) (M : ℝ)
    (y : C(K,ℝ) × ℝ) :
    ∃ x : (axis K).domain, (x : C(K,ℝ) × ℝ) + y ∈ cone F ν M := by
  obtain ⟨c,h⟩ := (isCompact_range y.1.continuous).bddBelow
  refine ⟨⟨(0,-c*M-y.2),rfl⟩,0,c,zero_valid ν,fun w => ?_,?_⟩
  · change c ≤ (0 : C(K,ℝ)) w + y.1 w + load F 0 w
    simpa only [load,Pi.zero_apply,Finset.sum_const_zero,ContinuousMap.zero_apply,zero_add,add_zero]
      using (show c ≤ y.1 w from h ⟨w,rfl⟩)
  change cost ν 0 - c*M ≤ -c*M-y.2+y.2
  simp [cost]

theorem functional [CompactSpace K] (hm : 0 ≤ M) (h : Fair F ν M) :
    ∃ L : C(K,ℝ) →ₗ[ℝ] ℝ, ∀ f : C(K,ℝ), ∀ P : I → ℝ → ℝ, Valid ν P →
      ∀ k : ℝ, (∀ x, k ≤ f x + load F P x) → k*M ≤ L f + cost ν P := by
  obtain ⟨g,eq,pos⟩ := riesz_extension _ (axis K) (axis_nonneg hm h) (axis_dense F ν M)
  have r (t : ℝ) : g (0,t) = t := eq ⟨(0,t),rfl⟩
  refine ⟨g.comp (LinearMap.inl ℝ C(K,ℝ) ℝ),?_⟩
  intro f P p k a
  have b := pos (f,cost ν P - k*M) ⟨P,k,p,a,le_rfl⟩
  rw [show (f,cost ν P - k*M) = (f,(0:ℝ))+(0,cost ν P - k*M) by simp, map_add,r] at b
  change k*M ≤ g (f,0) + cost ν P
  linarith only [b]

end
end CompactPacking
