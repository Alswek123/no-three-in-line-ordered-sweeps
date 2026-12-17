import SplitClass

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! A pivot sees the union before removal. The order is reversed for
sampling, and the least round of any containing cell resolves boundaries. -/

variable {Cell Point : Type} (covers : Cell → Point → Prop) (turn : Cell → ℕ)
variable (rank : Point → ℕ)

def Assigned : Prop :=
  ∀ p, (∃ c, covers c p ∧ turn c = rank p) ∧ ∀ c, covers c p → rank p ≤ turn c

def live (j : ℕ) : Set Point := {p | ∃ c, covers c p ∧ j ≤ turn c}

def past (p : Point) : Set Point := {q | rank p ≤ rank q}

theorem prefix_sub (hr : Assigned covers turn rank) (p : Point) :
    past rank p ⊆ live covers turn (rank p) := by
  intro q hq
  obtain ⟨c,hc,ht⟩ := (hr q).1
  exact ⟨c,hc,ht.symm ▸ (show rank p ≤ rank q from hq)⟩

theorem certified_order (hr : Assigned covers turn rank) (M : ℝ)
    (risk : Point → Set Point → ℝ) (mono : ∀ p, Monotone (risk p))
    (ok : ∀ c p, covers c p → risk p (live covers turn (turn c)) < M)
    (p : Point) {U : Set Point} (hu : U ⊆ past rank p) : risk p U < M := by
  obtain ⟨c,hc,ht⟩ := (hr p).1
  have h := ok c p hc
  rw [ht] at h
  exact lt_of_le_of_lt (mono p (hu.trans (prefix_sub covers turn rank hr p))) h

theorem distinct_tags {A : Type} (r : A → ℕ) (orient : A → Bool)
    (g₀ g₁ : A → Point) (hr : ∀ q, r q = rank (if orient q then g₁ q else g₀ q))
    (p q : A) (hq : r p ≤ r q) (he : orient q = orient p) :
    (if orient p then g₁ q else g₀ q) ∈ past rank
      (if orient p then g₁ p else g₀ p) := by
  rw [hr p,hr q,he] at hq
  exact hq

theorem integer_cover {ι : Type} (s : Finset ι) (N P : ℝ) (hn : 0 < N) (hp : 0 < P)
    (q : ι → ℝ) (a : ι → ℕ) (row : ∀ i ∈ s, q i ≤ (a i : ℝ)^2/(N*P^2))
    (V : ℕ) (hv : (∑ i ∈ s, (a i)^2) ≤ V) :
    (∑ i ∈ s, q i) ≤ V/(N*P^2) := by
  refine (sum_le_sum row).trans ?_
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hv

theorem signed_width (x x' y y' s s' z : ℝ) (hx : |x-x'| ≤ z)
    (hy : |y-y'| ≤ z) (hb : |y'| ≤ 1/2) (t u : ℝ)
    (hs : |s| ≤ t) (he : |s-s'| ≤ u) :
    |(x+s*y)-(x'+s'*y')| ≤ (1+t)*z+u/2 := by
  have hz : 0 ≤ z := (abs_nonneg _).trans hx
  have ha := mul_le_mul hs hy (abs_nonneg _) ((abs_nonneg _).trans hs)
  have hc := mul_le_mul he hb (abs_nonneg _) ((abs_nonneg _).trans he)
  rw [← abs_mul] at ha hc
  rw [show x+s*y-(x'+s'*y') = (x-x')+s*(y-y')+(s-s')*y' by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) hc).trans
  linarith

end Layers
end Reveal
