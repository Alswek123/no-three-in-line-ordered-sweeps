import WinProduct

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Every nonnegative affine function on the entire sign cube is safe. -/
variable {E V : Type*} [DecidableEq V] {D : ℕ} {A : E → Finset V} {s : E → ℝ}

def toggle (Y : Finset V) : Oper V where
  toFun W S := W (S ∆ Y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def affine (T : Finset V) (a : V → ℝ) (r : ℝ) : Oper V :=
  r • (LinearMap.id : Oper V) + ∑ v ∈ T, a v • toggle {v}

def cost (T : Finset V) (a : V → ℝ) (r : ℝ) (y : V → ℝ) :=
  r + ∑ v ∈ T, a v * y v

theorem Safe.nonnegTerm (A : E → Finset V) (s : E → ℝ) (v : V) (b : ℝ) :
    Safe A s 1 (|b| • (LinearMap.id : Oper V) + b • toggle {v}) := by
  by_cases h : 0 ≤ b
  · have he : |b| • (LinearMap.id : Oper V) + b • toggle {v} =
        (2*b) • indicator {v} 1 := by
      ext W S
      change |b| * W S + b*W (S ∆ {v}) = (2*b) * hit {v} 1 W S
      rw [abs_of_nonneg h]
      unfold hit
      ring
    rw [he]
    exact Safe.scale (Safe.ind _ _ (by norm_num) (by simp)) (by linarith)
  · have he : |b| • (LinearMap.id : Oper V) + b • toggle {v} =
        (-2*b) • indicator {v} (-1) := by
      ext W S
      change |b| * W S + b*W (S ∆ {v}) = (-2*b) * hit {v} (-1) W S
      rw [abs_of_nonpos (le_of_not_ge h)]
      unfold hit
      ring
    rw [he]
    exact Safe.scale (Safe.ind _ _ (by norm_num) (by simp)) (by linarith)

omit [DecidableEq V] in
theorem min_cube (T : Finset V) (a : V → ℝ) (r : ℝ)
    (h : ∀ y : V → ℝ, (∀ v, y v * y v = 1) → 0 ≤ cost T a r y) :
    ∑ v ∈ T, |a v| ≤ r := by
  let y : V → ℝ := fun v => if 0 ≤ a v then -1 else 1
  have eq : ∀ v, y v * y v = 1 := by
    intro v
    unfold y
    split <;> norm_num
  have hh := h y eq
  unfold cost at hh
  have hu : (∑ v ∈ T, a v * y v) = -∑ v ∈ T, |a v| := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro v _
    unfold y
    split
    next hv => rw [abs_of_nonneg hv]; ring
    next hv => rw [abs_of_nonpos (le_of_not_ge hv)]; ring
  rw [hu] at hh
  linarith

theorem safe_affine (A : E → Finset V) (s : E → ℝ) (T : Finset V) (a : V → ℝ) (r : ℝ)
    (h : ∀ y : V → ℝ, (∀ v, y v * y v = 1) → 0 ≤ cost T a r y) :
    Safe A s 1 (affine T a r) := by
  have hm := min_cube T a r h
  have h1 := Safe.scale (Safe.id A s 1) (sub_nonneg.mpr hm)
  have h2 := Safe.sum (U:=T) (f:=fun v =>
      |a v| • (LinearMap.id : Oper V) + a v • toggle {v})
      (fun v _ => Safe.nonnegTerm A s v (a v))
  have h3 := Safe.add h1 h2
  rw [sum_add_distrib, ← Finset.sum_smul, ← add_assoc, ← add_smul, sub_add_cancel] at h3
  exact h3

theorem safe_shift (A : E → Finset V) (s : E → ℝ) (T : Finset V) (a : V → ℝ) (r t : ℝ)
    (h : ∀ y : V → ℝ, (∀ v, y v * y v = 1) → t ≤ cost T a r y) :
    Safe A s 1 (affine T a r - t • (LinearMap.id : Oper V)) := by
  have eq : affine T a r - t • (LinearMap.id : Oper V) = affine T a (r-t) := by
    unfold affine
    simp only [sub_eq_add_neg,add_smul,neg_smul]
    abel
  rw [eq]
  apply safe_affine
  intro y hy
  have hh := h y hy
  unfold cost at *
  linarith

theorem safe_bounds (A : E → Finset V) (s : E → ℝ) (T : Finset V) (a : V → ℝ) (r R : ℝ)
    (h : ∀ y : V → ℝ, (∀ v, y v * y v = 1) → |cost T a r y| ≤ R) :
    Safe A s 1 (R • (LinearMap.id : Oper V) + affine T a r) ∧
    Safe A s 1 (R • (LinearMap.id : Oper V) - affine T a r) := by
  have ep : R • (LinearMap.id : Oper V) + affine T a r = affine T a (R+r) := by
    unfold affine
    rw [add_smul, add_assoc]
  have em : R • (LinearMap.id : Oper V) - affine T a r = affine T (-a) (R-r) := by
    unfold affine
    have he : ∀ v, (-a) v • toggle {v} = -(a v • toggle {v}) := by
      intro v
      ext W S
      change -a v * W (S ∆ {v}) = -(a v * W (S ∆ {v}))
      ring
    rw [sum_congr (s₁:=T) (s₂:=T) rfl (fun v _ => he v), sum_neg_distrib]
    simp only [sub_eq_add_neg,add_smul,neg_smul]
    abel
  rw [ep,em]
  constructor <;> apply safe_affine <;> intro y hy <;>
    have hh := abs_le.mp (h y hy) <;>
    simp only [cost, Pi.neg_apply, neg_mul, sum_neg_distrib] at * <;> linarith

end Bundles
end Reveal
