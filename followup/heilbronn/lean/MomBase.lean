import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Moment bounds by first appearances. The expectation need not be normalized.
One may therefore work either before or after tilting by a fixed pivot weight.
-/
namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {Ω J V G : Type*}

structure Positive (E : (Ω → ℝ) → ℝ) : Prop where
  mono : ∀ {f g}, (∀ ω, f ω ≤ g ω) → E f ≤ E g
  add : ∀ f g, E (fun ω => f ω + g ω) = E f + E g
  scale : ∀ (a : ℝ) f, E (fun ω => a * f ω) = a * E f

variable {E : (Ω → ℝ) → ℝ}

lemma Positive.zero (P : Positive E) : E (fun _ => 0) = 0 := by
  simpa using P.scale 0 (fun _ => 1)

lemma Positive.sum (P : Positive E) (s : Finset G) (f : G → Ω → ℝ) :
    E (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, E (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.zero]
  | @insert a s ha ih => simp only [sum_insert ha, P.add, ih]

lemma Positive.markov (P : Positive E) {Z Y W : Ω → ℝ} {t : ℝ} (k : ℕ)
    (hz : ∀ ω, 0 ≤ Z ω) (hy : ∀ ω, 0 ≤ Y ω) (ht : 0 ≤ t)
    (hw : ∀ ω, W ω ≤ Z ω) (cut : ∀ ω, 0 < W ω → t ≤ Y ω) :
    t ^ k * E W ≤ E (fun ω => Z ω * Y ω ^ k) := by
  rw [← P.scale]
  apply P.mono
  intro ω
  by_cases h : 0 < W ω
  · rw [mul_comm]
    exact mul_le_mul (hw ω) (pow_le_pow_left₀ ht (cut ω h) k)
      (pow_nonneg ht k) (hz ω)
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht k) (le_of_not_gt h)).trans
      (mul_nonneg (hz ω) (pow_nonneg (hy ω) k))

/-- `J` indexes observations. A site may carry several kinds of observation.
The first occurrence costs `mass`, later ones at the same site cost `cap`. -/
structure Atoms (Ω J V : Type*) where
  site : J → V
  obs : J → Ω → ℝ
  cap : J → ℝ
  mass : J → ℝ
  pos : ∀ j ω, 0 ≤ obs j ω
  ub : ∀ j ω, obs j ω ≤ cap j
  cap_pos : ∀ j, 0 ≤ cap j
  mass_pos : ∀ j, 0 ≤ mass j

namespace Atoms
variable (a : Atoms Ω J V) [DecidableEq V] [DecidableEq J]

def obsProd (s : Finset J) (ω : Ω) := ∏ j ∈ s, a.obs j ω
def massProd (s : Finset J) := ∏ j ∈ s, a.mass j
def total (U : Finset G) (group : G → Finset J) (ω : Ω) :=
  ∑ g ∈ U, a.obsProd (group g) ω

def first (s t : Finset J) : Finset J := t.filter (fun j => a.site j ∉ s.image a.site)
def next (s t : Finset J) : Finset J := s ∪ a.first s t
def repeatCap (s t : Finset J) := ∏ j ∈ t with a.site j ∈ s.image a.site, a.cap j
def price (S : Finset V) (t : Finset J) :=
  ∏ j ∈ t, if a.site j ∈ S then a.cap j else a.mass j

omit [DecidableEq V] [DecidableEq J] in
lemma obs_nonneg (s : Finset J) (ω : Ω) : 0 ≤ a.obsProd s ω :=
  prod_nonneg fun j _ => a.pos j ω

omit [DecidableEq V] [DecidableEq J] in
lemma mass_nonneg (s : Finset J) : 0 ≤ a.massProd s :=
  prod_nonneg fun j _ => a.mass_pos j

omit [DecidableEq V] [DecidableEq J] in
lemma total_nonneg (U : Finset G) (group : G → Finset J) (ω : Ω) :
    0 ≤ a.total U group ω := sum_nonneg fun _ _ => a.obs_nonneg _ _

omit [DecidableEq J] in
lemma price_nonneg (S : Finset V) (t : Finset J) : 0 ≤ a.price S t := by
  apply prod_nonneg
  intro j _
  split
  · exact a.cap_pos j
  · exact a.mass_pos j

omit [DecidableEq J] in
lemma repeat_nonneg (s t : Finset J) : 0 ≤ a.repeatCap s t :=
  prod_nonneg fun j _ => a.cap_pos j

omit [DecidableEq J] in
lemma fresh (s t : Finset J) : Disjoint s (a.first s t) := by
  exact disjoint_left.mpr fun j hj h => (mem_filter.mp h).2 (mem_image_of_mem a.site hj)

lemma next_card (s t : Finset J) : (a.next s t).card ≤ s.card + t.card :=
  (card_union_le _ _).trans (Nat.add_le_add_left (card_filter_le _ _) _)

lemma next_site {s t : Finset J} (hs : Set.InjOn a.site ↑s) (ht : Set.InjOn a.site ↑t) :
    Set.InjOn a.site ↑(a.next s t) := by
  rw [next, coe_union, Set.injOn_union (Finset.disjoint_coe.mpr (a.fresh s t))]
  exact ⟨hs, ht.mono (coe_subset.mpr (filter_subset _ _)),
    fun _ hj _ hk h => (mem_filter.mp hk).2 (mem_image.mpr ⟨_,hj,h⟩)⟩

lemma valuation (s t : Finset J) :
    a.repeatCap s t * a.massProd (a.next s t) = a.massProd s * a.price (s.image a.site) t := by
  simp only [price, prod_ite, next, massProd, prod_union (a.fresh s t), repeatCap]
  unfold first
  ring

lemma observation (s t : Finset J) (ω : Ω) :
    a.obsProd s ω * a.obsProd t ω ≤ a.repeatCap s t * a.obsProd (a.next s t) ω := by
  have hu : (∏ j ∈ t with a.site j ∈ s.image a.site, a.obs j ω) ≤ a.repeatCap s t :=
    prod_le_prod (fun j _ => a.pos j ω) (fun j _ => a.ub j ω)
  calc
    _ = (∏ j ∈ t with a.site j ∈ s.image a.site, a.obs j ω) * a.obsProd (a.next s t) ω := by
      simp only [obsProd, next, prod_union (a.fresh s t)]
      rw [← prod_filter_mul_prod_filter_not t (fun j => a.site j ∈ s.image a.site)]
      unfold first
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (a.obs_nonneg _ _)

end Atoms
end
end Heil.Mom
