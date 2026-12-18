import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
variable (E : I → I → I → Prop) (L : I → Finset C) (d : C)

def Rotate : Prop := ∀ i j k, E i j k → E j k i

def Distinct : Prop := ∀ i j k, E i j k → i ≠ j ∧ i ≠ k ∧ j ≠ k

def links (s : Finset I) (i : I) : Finset (I × I) :=
  (s ×ˢ s).filter fun p => E i p.1 p.2

def Good (s : Finset I) (f : I → C) : Prop :=
  (∀ x ∈ s, f x ∈ L x) ∧
  (∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, E i j k → f i = f j → f i ≠ f k)

def configs (s : Finset I) : Finset (I → C) :=
  univ.filter fun f => Good E L s f ∧ ∀ i, i ∉ s → f i = d

def seeds (s : Finset I) (v : I) := configs E L d s ×ˢ L v

def clash (s : Finset I) (v : I) (p : I × I) : Finset ((I → C) × C) :=
  (seeds E L d s v).filter fun z => z.1 p.1 = z.2 ∧ z.1 p.2 = z.2

def forbidden (s : Finset I) (v : I) :=
  (links E s v).biUnion (clash E L d s v)

def extend (v : I) (z : (I → C) × C) := Function.update z.1 v z.2

lemma config_iff {s : Finset I} {f : I → C} :
    f ∈ configs E L d s ↔ Good E L s f ∧ ∀ i, i ∉ s → f i = d := by
  simp only [configs,mem_filter,mem_univ,true_and]

omit [Fintype I] [DecidableEq I] in
lemma links_iff {s : Finset I} {v i j : I} :
    (i,j) ∈ links E s v ↔ (i ∈ s ∧ j ∈ s) ∧ E v i j := by
  simp only [links,mem_filter,mem_product]

omit [Fintype I] [DecidableEq I] in
lemma links_mono {s t : Finset I} (h : s ⊆ t) (v : I) : links E s v ⊆ links E t v := by
  rintro ⟨i,j⟩ hp
  obtain ⟨⟨hi,hj⟩,he⟩ := (links_iff E).mp hp
  exact (links_iff E).mpr ⟨⟨h hi,h hj⟩,he⟩

lemma restrict_config {s : Finset I} {f : I → C} (hf : f ∈ configs E L d s) (i : I) :
    Function.update f i d ∈ configs E L d (s.erase i) := by
  obtain ⟨⟨a,b⟩,h⟩ := (config_iff E L d).mp hf
  apply (config_iff E L d).mpr
  simp only [mem_erase]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    rw [Function.update_of_ne ne]
    exact a x hx
  · intro x hx y hy z hz e
    obtain ⟨nx,ux⟩ := mem_erase.mp hx
    obtain ⟨ny,uy⟩ := mem_erase.mp hy
    obtain ⟨nz,uz⟩ := mem_erase.mp hz
    rw [Function.update_of_ne nx,Function.update_of_ne ny,Function.update_of_ne nz]
    exact b x ux y uy z uz e
  · intro x hx
    by_cases eq : x = i
    · subst x; exact Function.update_self ..
    · rw [Function.update_of_ne eq]
      exact h x (fun u => hx ⟨eq,u⟩)

end
end ArcColour
