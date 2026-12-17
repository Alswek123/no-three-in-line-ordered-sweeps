import RankLine

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! Only one member of each ordered triple carries the full charge.
Rotate the roles to bound a symmetric product. -/
variable {V : Type}

def paid (s : Finset V) (f : V → V → V → ℝ) : ℝ :=
   ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z

theorem product_dominates (s : Finset V) (c l b : V → ℝ)
    (T f : V → V → V → ℝ) (k : ℝ)
    (hl : ∀ x, 0 ≤ l x) (hc : ∀ x, 0 ≤ c x)
    (hn : ∀ x y z, 0 ≤ T x y z)
    (hr : ∀ x y z, T y z x = T x y z)
    (hd : ∀ x y z, k^2*(l x*l y*l z*c x^3*T x y z) ≤ f x y z)
    (hb : ∀ x, b x = l x*c x) :
    k^2 * tris s b T ≤ paid s f := by
  have e : 3*k^2 * tris s b T ≤
      ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, (f x y z + f y z x + f z x y) := by
    unfold tris
    simp only [mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    have d := mul_le_mul_of_nonneg_right (amgm _ _ _ (hc x) (hc y) (hc z))
      (mul_nonneg (sq_nonneg k) (mul_nonneg
        (mul_nonneg (mul_nonneg (hl x) (hl y)) (hl z)) (hn x y z)))
    have b1 := hd y z x
    have b2 := hd z x y
    rw [hr x y z] at b1
    rw [hr y z x,hr x y z] at b2
    rw [hb x,hb y,hb z]
    linarith only [d,hd x y z,b1,b2]
  simp only [sum_add_distrib] at e
  have h1 := rotate s f
  have h2 := rotate s (fun x y z => f y z x)
  unfold paid
  linarith only [e,h1,h2]

theorem paid_line (s : Finset V) (c l b : V → ℝ)
    (E : V → V → ℝ) (T f : V → V → V → ℝ) (k : ℝ)
    (hl : ∀ x, 0 ≤ l x) (hc : ∀ x, 0 ≤ c x)
    (he : ∀ x y, 0 ≤ E x y) (hn : ∀ x y z, 0 ≤ T x y z)
    (hr : ∀ x y z, T y z x = T x y z)
    (ht : ∀ x y z, 1-E x y-E y z-E z x ≤ T x y z)
    (hd : ∀ x y z, k^2*(l x*l y*l z*c x^3*T x y z) ≤ f x y z)
    (hb : ∀ x, b x = l x*c x) {v : ℝ} (hv : 0 ≤ v) :
    k^2*(3*v^2*(∑ x ∈ s, b x)-2*v^3-6*v*pairs s b E) ≤ paid s f := by
  have h : ∀ x, 0 ≤ b x := fun x => by rw [hb x]; exact mul_nonneg (hl x) (hc x)
  exact (mul_le_mul_of_nonneg_left (line s b E T h he hn ht hv)
    (sq_nonneg k)).trans (product_dominates s c l b T f k hl hc hn hr hd hb)

end Ranked
end Reveal
