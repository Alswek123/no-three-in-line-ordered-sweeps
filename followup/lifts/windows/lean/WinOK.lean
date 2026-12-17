import WinKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Truncated positivity and the XOR equations. A sign polynomial has
a finite list of character supports and real coefficients. -/
variable {E V : Type*} [DecidableEq V] {D : ℕ} {A : E → Finset V} {s : E → ℝ}

abbrev Kernel (V : Type*) := Finset V → ℝ

def form {I : Type} (T : Finset I) (X : I → Finset V) (c : I → ℝ)
    (W : Kernel V) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, c i * c j * W (X i ∆ X j)

structure OK (A : E → Finset V) (s : E → ℝ) (D : ℕ) (W : Kernel V) : Prop where
  pos : ∀ {I : Type} (T : Finset I) (X : I → Finset V) (c : I → ℝ),
    (∀ i ∈ T, (X i).card ≤ D) → 0 ≤ form T X c W
  xor : ∀ (i : E) (S : Finset V), S.card ≤ 2*D → (S ∆ A i).card ≤ 2*D →
    W (S ∆ A i) = W S * s i

theorem init (h : Expands A D) (hs : ∀ i, s i * s i = 1) (hd : 0 < D) :
    OK A s D (mom A D s) :=
  ⟨fun T X c hx => psd h hs T X hx c, shift h hs hd⟩

variable {W U : Kernel V}

theorem form_add {I : Type} (T : Finset I) (X : I → Finset V) (c : I → ℝ)
    (W U : Kernel V) :
    form T X c (fun S => W S + U S) = form T X c W + form T X c U := by
  simp only [form, mul_add, sum_add_distrib]

theorem form_smul {I : Type} (T : Finset I) (X : I → Finset V) (c : I → ℝ)
    (r : ℝ) (W : Kernel V) :
    form T X c (fun S => r * W S) = r * form T X c W := by
  simp only [form,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem OK.lower (hw : OK A s D W) {d : ℕ} (hle : d ≤ D) : OK A s d W := by
  constructor
  · intro I T X c hx
    exact hw.pos T X c fun i hi => le_trans (hx i hi) hle
  · intro i S h0 h1
    exact hw.xor i S (by omega) (by omega)

theorem OK.add (hw : OK A s D W) (hu : OK A s D U) :
    OK A s D (fun S => W S + U S) := by
  constructor
  · intro I T X c hx
    rw [form_add]
    exact add_nonneg (hw.pos _ _ _ hx) (hu.pos _ _ _ hx)
  · intro i S h0 h1
    simp only [hw.xor i S h0 h1, hu.xor i S h0 h1, add_mul]

theorem OK.scale (hw : OK A s D W) {r : ℝ} (hr : 0 ≤ r) :
    OK A s D (fun S => r * W S) := by
  constructor
  · intro I T X c hx
    rw [form_smul]
    exact mul_nonneg hr (hw.pos _ _ _ hx)
  · intro i S h0 h1
    simp only [hw.xor i S h0 h1, mul_assoc]

theorem OK.eq_on (hw : OK A s D W) (he : ∀ S : Finset V, S.card ≤ 2*D → W S = U S) :
    OK A s D U := by
  constructor
  · intro I T X c hx
    apply le_trans (hw.pos T X c hx)
    exact le_of_eq (sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      congrArg (c i * c j * ·) (he (X i ∆ X j)
        (by have := delta_le (X i) (X j); have h' := hx i hi; have h'' := hx j hj; omega)))
  · intro i S h0 h1
    rw [← he _ h1, ← he _ h0, hw.xor i S h0 h1]

theorem OK.mass (hw : OK A s D W) : 0 ≤ W ∅ := by
  simpa [form] using hw.pos ({()} : Finset Unit) (fun _ => ∅) (fun _ => 1) (by simp)

end Bundles
end Reveal
