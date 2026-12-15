import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]

/-- Polynomials in y with coefficients in K[x]. -/
abbrev Bi (K : Type*) [Field K] := Polynomial (Polynomial K)

/-- Send x to y and y to xy. Taking the new y-degree gives total degree. -/
def spread : Bi K →+* Bi K :=
  eval₂RingHom (eval₂RingHom (C.comp C) X) (C X * X)

theorem spread_coeff (p : Bi K) (n j : ℕ) :
    ((spread p).coeff n).coeff j =
    if j ≤ n then (p.coeff j).coeff (n-j) else 0 := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf,hg,ite_add_ite]
  | monomial k a =>
    have he : spread (monomial k a) = a.map C * (C X * X)^k := by
      simp [spread, eval₂_monomial, Polynomial.map]
    rw [he,mul_pow,← mul_assoc,coeff_mul_X_pow']
    by_cases h : k ≤ n
    · rw [if_pos h,← map_pow,coeff_mul_C,coeff_map, coeff_C_mul,coeff_X_pow,
        coeff_monomial]
      by_cases t : j = k
      · subst j
        simp [h]
      simp [t,Ne.symm t]
    · rw [if_neg h, coeff_zero,coeff_monomial]
      split_ifs <;> simp_all

theorem spread_inj : Function.Injective (@spread K _) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext i j
  have h := spread_coeff p (j+i) i
  simpa [hp] using h.symm

def td (p : Bi K) := (spread p).natDegree

theorem td_le {p : Bi K} {d : ℕ} : td p ≤ d ↔
    ∀ i j : ℕ, d < i+j → (p.coeff i).coeff j = 0 := by
  rw [td, natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h i j hij
    have w := spread_coeff p (i+j) i
    simpa [h _ hij] using w.symm
  · intro h n hn
    ext i
    rw [spread_coeff, coeff_zero]
    split
    · apply h
      omega
    · rfl

@[simp] theorem td_zero : td (0 : Bi K) = 0 := by simp [td]

theorem td_mul {p q : Bi K} (hp : p ≠ 0) (hq : q ≠ 0) :
    td (p*q) = td p + td q := by
  unfold td
  rw [map_mul,natDegree_mul (by simpa using spread_inj.ne hp)
    (by simpa using spread_inj.ne hq)]

theorem td_mul_le (p q : Bi K) : td (p*q) ≤ td p + td q := by
  unfold td
  rw [map_mul]
  exact natDegree_mul_le

theorem td_add_le (p q : Bi K) : td (p+q) ≤ max (td p) (td q) := by
  unfold td
  rw [map_add]
  exact natDegree_add_le _ _

theorem td_sub_le (p q : Bi K) : td (p-q) ≤ max (td p) (td q) := by
  unfold td
  rw [map_sub]
  exact natDegree_sub_le _ _

@[simp] theorem td_X : td (X : Bi K) = 1 := by
  simp [td,spread]

@[simp] theorem td_C (a : K[X]) : td (C a) = a.natDegree := by
  have h : spread (C a) = a.map C := by
    simp [spread, Polynomial.map]
  rw [td,h,natDegree_map_eq_of_injective C_injective]

theorem td_bound {p : Bi K} {d : ℕ} (hp : td p ≤ d)
    (i : ℕ) (hn : p.coeff i ≠ 0) : (p.coeff i).natDegree + i ≤ d := by
  by_contra! h
  exact (leadingCoeff_ne_zero.mpr hn) ((td_le.mp hp) i _ (by omega))

theorem td_eval {p : Bi K} {u : K[X]} (hu : u.natDegree ≤ 1) :
    (p.eval u).natDegree ≤ td p := by
  rw [eval_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro i _
  by_cases h : p.coeff i = 0
  · simp [h]
  exact natDegree_mul_le.trans ((Nat.add_le_add_left
    ((natDegree_pow u i).trans_le (by simpa using Nat.mul_le_mul_left i hu)) _).trans
      (td_bound le_rfl i h))

end OddSecants
