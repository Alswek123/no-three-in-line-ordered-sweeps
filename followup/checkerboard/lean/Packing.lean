import GridSites
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Equivalence between a bound for every finite line cover and the
existence of a fractional packing. No LP solver is used. -/
open Set
namespace Board.Grid
noncomputable section

variable {n : ℕ} {e : ℤ}

theorem pay_line (p : Fin 4 → ℤ → ℝ) (w : Site n e → ℝ) (r : Fin 4) :
    (∑ q : Site n e, p r (level e r q)*w q) = ∑ k ∈ levels n e r, p r k * load w r k := by
  have hw (q : Site n e) (_ : q ∈ Finset.univ) : level e r q ∈ levels n e r := belongs q r
  rw [← Finset.sum_fiberwise_of_maps_to hw (fun q : Site n e => p r (level e r q)*w q)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_filter,load,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : level e r q = k <;> simp [h]

theorem pay_bound {p : Fin 4 → ℤ → ℝ} (hp : ∀ r k, 0 ≤ p r k)
    {w : Site n e → ℝ} (hw : Pack w) {f : Site n e → ℝ}
    (pt : ∀ q, f q ≤ cost4 p e q.val.1 q.val.2) :
    (∑ q, f q*w q) ≤ invoice n e p := by
  calc
    _ ≤ ∑ q : Site n e, (∑ r, p r (level e r q))*w q := by
      apply Finset.sum_le_sum
      intro q _
      rw [cost_sum]
      exact mul_le_mul_of_nonneg_right (pt q) (hw.1 q)
    _ = ∑ r, ∑ k ∈ levels n e r, p r k * load w r k := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => pay_line p w r
    _ ≤ _ := by
      unfold invoice
      rw [mul_comm]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hw.2 r k) (hp r k)

theorem weak_dual {p : Fin 4 → ℤ → ℝ} (hp : GridCover n e p) {w : Site n e → ℝ}
    (hw : Pack w) : (∑ q, w q) ≤ invoice n e p := by
  simpa using pay_bound hp.1 hw (f:=fun _ => 1) hp.2

abbrev Loads := Fin 4 → ℤ → ℝ
def limitLoads : Loads := fun _ _ => 2
def unitLine (r : Fin 4) (k : ℤ) : Loads := fun d i =>
  if r=d then (if k=i then 1 else 0) else 0

def inc (q : Site n e) : Loads := ∑ r, unitLine r (level e r q)

theorem inc_eval (q : Site n e) (d : Fin 4) (i : ℤ) :
    inc q d i = if level e d q = i then 1 else 0 := by
  simp [inc,Finset.sum_apply,unitLine]

def projection (n : ℕ) (e : ℤ) : (Site n e → ℝ) →ₗ[ℝ] Loads where
  toFun w := ∑ q, w q • inc q
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum,smul_smul]

theorem eval_proj (w : Site n e → ℝ) (r : Fin 4) (k : ℤ) :
    projection n e w r k = load w r k := by
  change (∑ q, w q • inc q : Loads) r k = _
  simp [Finset.sum_apply,inc_eval,load,mul_ite]

theorem proj_cont (n : ℕ) (e : ℤ) : Continuous (projection n e) := by
  change Continuous (fun w : Site n e → ℝ => ∑ q, w q • inc q)
  apply continuous_finset_sum
  intro q _
  exact (continuous_apply q).smul continuous_const

def masses (n : ℕ) (e : ℤ) (M : ℝ) :=
  {w : Site n e → ℝ | (∀ q, 0 ≤ w q) ∧ (∑ q, w q) = M}

theorem masses_compact (n : ℕ) (e : ℤ) (M : ℝ) : IsCompact (masses n e M) := by
  have eq : masses n e M = Set.Icc (0 : Site n e → ℝ) (fun _ => M) ∩
      {w : Site n e → ℝ | (∑ q, w q) = M} := by
    ext w
    constructor
    · rintro ⟨nn,s⟩
      refine ⟨⟨nn,fun q => ?_⟩,s⟩
      change w q ≤ M
      rw [← s]
      exact Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ q)
    · rintro ⟨⟨nn,_⟩,s⟩
      exact ⟨nn,s⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finset_sum _ fun q _ => continuous_apply q) continuous_const)

theorem masses_convex (n : ℕ) (e : ℤ) (M : ℝ) : Convex ℝ (masses n e M) := by
  rintro x ⟨px,sx⟩ y ⟨py,sy⟩ a b pa pb h
  constructor
  · intro i
    exact add_nonneg (mul_nonneg pa (px i)) (mul_nonneg pb (py i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [sx,sy,← add_mul,h,one_mul]

theorem admissible_compact (n : ℕ) (e : ℤ) (M : ℝ) :
    IsCompact (projection n e '' masses n e M) :=
  (masses_compact n e M).image (proj_cont n e)

theorem disjoint_of_failure {M : ℝ} (bad : M ∉ values n e) :
    Disjoint (Iic limitLoads) (projection n e '' masses n e M) := by
  apply Set.disjoint_left.mpr
  rintro z hi ⟨w,⟨nn,sm⟩,rfl⟩
  apply bad
  refine ⟨w,⟨nn,fun r k => ?_⟩,sm⟩
  rw [← eval_proj]
  exact hi r k

end
end Board.Grid
