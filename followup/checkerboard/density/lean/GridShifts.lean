import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace GridDensity
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

abbrev Site := ℤ × ℤ

def moved (s : Finset Site) (a : Site) : Finset Site :=
  s.image (fun x => x + a)

def starts (s : Finset Site) (h : Site) : Finset Site :=
  s.filter (fun x => x + h ∈ s)

def hits (s t : Finset Site) (z : Site) : ℕ :=
  ∑ a ∈ t, if z - a ∈ s then 1 else 0

def mult (s : Finset Site) (h : Site) : ℕ := (starts s h).card

def Covers (b s t : Finset Site) : Prop :=
  ∀ x ∈ s, ∀ a ∈ t, x + a ∈ b

lemma moved_card (s : Finset Site) (a : Site) : (moved s a).card = s.card := by
  exact card_image_of_injective _ (fun _ _ h => add_right_cancel h)

lemma mem_moved (s : Finset Site) (a z : Site) : z ∈ moved s a ↔ z - a ∈ s := by
  simp only [moved, mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · intro h
    exact ⟨z-a,h,sub_add_cancel z a⟩

lemma mult_zero (s : Finset Site) : mult s 0 = s.card := by
  have h : starts s 0 = s := by ext x; simp [starts]
  rw [mult,h]

lemma mult_formula (s : Finset Site) (h : Site) :
    mult s h = ∑ x ∈ s, if x+h ∈ s then 1 else 0 := by
  simp [mult,starts, ← sum_filter]

lemma overlap (b s t : Finset Site) (cov : Covers b s t) (a d : Site) (ha : a ∈ t) :
    (∑ z ∈ b, (if z-a ∈ s then 1 else 0 : ℕ) * (if z-d ∈ s then 1 else 0)) =
    mult s (a-d) := by
  have eq : b.filter (fun z => z-a ∈ s) = moved s a := by
    ext z
    rw [mem_filter,mem_moved]
    constructor
    · exact And.right
    · intro h
      exact ⟨by simpa using cov (z-a) h a ha, h⟩
  simp only [ite_mul,one_mul,zero_mul]
  rw [←sum_filter,eq,moved, sum_image, mult_formula]
  · apply sum_congr rfl
    intro x _
    rw [add_sub_assoc]
  · intro x _ y _ h
    exact add_right_cancel h

lemma square_hits (b s t : Finset Site) (cov : Covers b s t) :
    ∑ z ∈ b, (hits s t z)^2 = ∑ a ∈ t, ∑ d ∈ t, mult s (a-d) := by
  simp only [hits,pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  refine sum_congr rfl fun d _ => Eq.trans ?_ (overlap b s t cov a d ha)
  exact sum_congr rfl fun z _ => mul_comm _ _

end GridDensity
