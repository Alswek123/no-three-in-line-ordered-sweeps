import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Balance
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {ι : Type} [Fintype ι]

/-- Identity plus the column errors, normalized by the simplex radius. -/
def change (E : ι → ι → ℚ) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun x i := x i + ∑ j, E i j * x j
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
    simp only [mul_left_comm]

theorem row_error {E : ι → ι → ℚ} {b : ℚ}
    (hsize : (Fintype.card ι : ℚ)*b = 1)
    (hE : ∀ i j, |E i j| ≤ b/4)
    (x : ι → ℚ) {k : ι} (hmax : ∀ j, |x j| ≤ |x k|) (i : ι) :
    |∑ j, E i j * x j| ≤ |x k|/4 := by
  calc
    _ ≤ ∑ j, |E i j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, b/4 * |x k| := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hE i j) (hmax j) (abs_nonneg _) ((abs_nonneg _).trans (hE i j))
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      nlinarith only [congrArg (fun z : ℚ => z * |x k|) hsize]

variable [Nonempty ι]

theorem change_injective {E : ι → ι → ℚ} {b : ℚ}
    (hsize : (Fintype.card ι : ℚ)*b = 1)
    (hE : ∀ i j, |E i j| ≤ b/4) :
    Function.Injective (change E) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => |x j|) univ_nonempty
  have h : ∀ j, |x j| ≤ |x k| := fun j => hk j (mem_univ _)
  have e : x k + ∑ j, E k j * x j = 0 := congrFun hx k
  have r := row_error hsize hE x h k
  rw [show (∑ j, E k j * x j) = -x k from by linarith, abs_neg] at r
  ext i
  exact abs_eq_zero.mp (by linarith [abs_nonneg (x i), h i])

theorem positive_solution {E : ι → ι → ℚ} {b : ℚ} (hb : 0 < b)
    (hsize : (Fintype.card ι : ℚ)*b = 1) (hE : ∀ i j, |E i j| ≤ b/4)
    (hcol : ∀ j, ∑ i, E i j = 0) :
    ∃ x : ι → ℚ, (∀ i, 0 < x i) ∧ (∑ i, x i) = 1 ∧
      ∀ i, x i + ∑ j, E i j * x j = b := by
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (change_injective hsize hE)
    (fun _ => b)
  have eq : ∀ i, x i + ∑ j, E i j * x j = b := fun i => congrFun hx i
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => |x j|) univ_nonempty
  have h : ∀ j, |x j| ≤ |x k| := fun j => hk j (mem_univ _)
  refine ⟨x,?_,?_,eq⟩
  · have bound : |x k| ≤ 4*b/3 := by
      have ep := eq k
      obtain ⟨l,u⟩ := abs_le.mp (row_error hsize hE x h k)
      rcases le_total 0 (x k) with r|r
      · rw [abs_of_nonneg r] at *
        linarith
      · rw [abs_of_nonpos r] at *
        linarith
    intro i
    have u := (abs_le.mp (row_error hsize hE x h i)).2
    linarith [eq i]
  · have e := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
    rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul, hsize] at e
    simp only [← sum_mul,hcol,zero_mul,sum_const_zero,add_zero] at e
    exact e

variable [DecidableEq ι]

def corner (m : ι → ℚ) (τ b : ℚ) (i j : ι) : ℚ :=
  m i + τ*((if i = j then 1 else 0)-b)

omit [Nonempty ι] in
theorem corner_mass {m : ι → ℚ} {τ b : ℚ}
    (hsize : (Fintype.card ι : ℚ)*b = 1) (j : ι) :
    (∑ i, corner m τ b i j) = ∑ i, m i := by
  unfold corner
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_eq', if_pos (mem_univ j),
    sum_const, card_univ, nsmul_eq_mul, hsize]
  ring

/-- Nearby rational, equal-total columns enclose their exact centre. -/
theorem exact_mix {m : ι → ℚ} {A : ι → ι → ℚ} {τ b : ℚ}
    (hb : 0 < b) (ht : 0 < τ) (hsize : (Fintype.card ι : ℚ)*b = 1)
    (hcol : ∀ j, (∑ i, A i j) = ∑ i, m i)
    (happrox : ∀ i j, |A i j - corner m τ b i j| ≤ b/4*τ) :
    ∃ x : ι → ℚ, (∀ i, 0 < x i) ∧ (∑ i, x i) = 1 ∧
      ∀ i, (∑ j, x j * A i j) = m i := by
  let E := fun i j => (A i j - corner m τ b i j)/τ
  have hE : ∀ i j, |E i j| ≤ b/4 := by
    intro i j
    apply le_of_mul_le_mul_right _ ht
    have e : |E i j| * τ = |A i j - corner m τ b i j| := by
      have ee : E i j * τ = A i j - corner m τ b i j := div_mul_cancel₀ _ ht.ne'
      rw [← ee, abs_mul, abs_of_pos ht]
    exact e.le.trans (happrox i j)
  have ec : ∀ j, ∑ i, E i j = 0 := by
    intro j
    unfold E
    simp only [div_eq_mul_inv]
    rw [← sum_mul, sum_sub_distrib,hcol,corner_mass hsize,sub_self,zero_mul]
  obtain ⟨x,hx,xs,e⟩ := positive_solution hb hsize hE ec
  refine ⟨x,hx,xs,?_⟩
  intro i
  have id : ∀ j, x j * A i j =
      m i * x j + τ*((if i = j then x j else 0) + E i j * x j - b*x j) := by
    intro j
    have ee : E i j * τ = A i j - corner m τ b i j := div_mul_cancel₀ _ ht.ne'
    have shift : A i j = E i j*τ + corner m τ b i j := by linarith
    rw [shift,corner]
    split <;> ring
  simp_rw [id]
  rw [sum_add_distrib,← mul_sum,xs,← mul_sum,sum_sub_distrib,sum_add_distrib,
    Fintype.sum_ite_eq i x,e,← mul_sum,xs]
  ring

end Balance
