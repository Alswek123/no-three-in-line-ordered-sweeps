import DiamondOrder

open Finset
noncomputable section
namespace Reveal
namespace Diamond

/-! Aggregation over a specified list of lines. The geometric construction
chooses each admissible line once. No geometry is needed for this inequality. -/

variable {V I : Type} [LinearOrder V] (p : V → ℝ) (s : Finset V)
  (a : Finset I) (b : I → Finset V) (u : I → ℝ)

def mass (s : Finset V) : ℝ := ∑ x ∈ s, p x

def load (w : I → ℝ) : ℝ := ∑ i ∈ a, w i * amount p (b i)

def weight (i : I) : ℝ := clip (mass p (b i)) (u i)

def bill (t : ℝ) : ℝ :=
  3*(∑ i ∈ a, (u i)^2 * mass p (b i)) - 2*(∑ i ∈ a, (u i)^3) -
    9*t*(∑ i ∈ a, (u i)^2)

variable {p u} {t : ℝ}

theorem line (hp : ∀ x, 0 ≤ p x) (ht : 0 ≤ t) (h : ∀ x, p x ≤ t)
    {v : ℝ} (hv : 0 ≤ v) :
    3*v^2*mass p s - 2*v^3 - 9*t*v^2 ≤ 6*(clip (mass p s) v * amount p s) := by
  have H := clip_tangent (show 0 ≤ mass p s from sum_nonneg fun x _ => hp x)
    hv ht (order_cube s hp ht h)
  linarith

theorem clipped_total (hp : ∀ x, 0 ≤ p x) (ht : 0 ≤ t) (h : ∀ x, p x ≤ t)
    (hu : ∀ i, 0 ≤ u i) :
    bill p a b u t ≤ 6*load p a b (weight p b u) := by
  unfold bill load weight
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  simpa only [mul_assoc] using line (b i) hp ht h (hu i)

theorem amount_nn (hp : ∀ x, 0 ≤ p x) :
    0 ≤ amount p s := by
  rw [← mul_nonneg_iff_of_pos_left (show (0:ℝ)<2 by norm_num),← sum_late]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ =>
    late_nonneg hp x y z

theorem unclipped_total (hp : ∀ x, 0 ≤ p x) (ht : 0 ≤ t) (h : ∀ x, p x ≤ t)
    (hu : ∀ i, 0 ≤ u i) :
    bill p a b u t ≤ 6*(∑ i ∈ a, amount p (b i)) := by
  apply (clipped_total a b hp ht h hu).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_left (amount_nn (b i) hp) (clip_range _ _).2

omit [LinearOrder V] in
theorem marginal {q f : V → ℝ} {z : ℝ}
    (hp : ∀ x, 0 ≤ p x) (h : ∀ x ∈ s, z ≤ q x + f x) :
    z*mass p s - ∑ x ∈ s, p x*f x ≤ ∑ x ∈ s, p x*q x := by
  unfold mass
  rw [sub_le_iff_le_add,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [← mul_add,mul_comm z]
  exact mul_le_mul_of_nonneg_left (h x hx) (hp _)

theorem split_missing [DecidableEq I] {A D l T S : I → ℝ} {L : ℝ}
    (h₀ : ∀ i ∈ a, D i ≤ T i)
    (h₁ : ∀ i ∈ a, A i ≤ T i + L*l i)
    (r : Finset I) (hr : r ⊆ a)
    (hs : ∀ i ∈ r, A i - D i ≤ S i) :
    (∑ i ∈ a, (A i - T i)) - L*(∑ i ∈ a \ r, l i) ≤ ∑ i ∈ r, S i := by
  have a₁ := sum_le_sum (s:=r) (f:=fun i => A i - T i) fun i hi =>
    (sub_le_sub_left (h₀ i (hr hi)) _).trans (hs i hi)
  have a₂ := sum_le_sum (s:=a \ r) (f:=fun i => A i - T i)
    (g:=fun i => L*l i) fun i hi => by
      have e := h₁ i (mem_sdiff.mp hi).1
      exact sub_le_iff_le_add'.mpr e
  dsimp only at a₁ a₂
  rw [← sum_sdiff hr, mul_sum]
  linarith

end Diamond
end Reveal
