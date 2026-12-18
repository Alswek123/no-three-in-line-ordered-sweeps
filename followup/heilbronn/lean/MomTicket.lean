import MomMixed
import Mathlib.Data.Finset.Sigma

/-!
For a fixed centre i each side offers a list of witnesses and possibly a
constant 1. We represent the latter by i itself. Equal witnesses use a
single observation, since Xᵣ² ≤ Xᵣ.
-/
namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {Ω V : Type*} [DecidableEq V] {X Y : V → Ω → ℝ} {m β : ℝ}

def choices (i : V) (W : Finset V) (h : Prop) : Finset V :=
  if h then insert i W else W

def optionVal (f : V → ℝ) (i r : V) : ℝ := if r = i then 1 else f r

lemma choices_sum (f : V → ℝ) {i : V} {W : Finset V} (hi : i ∉ W) (h : Prop) :
    ∑ r ∈ choices i W h, optionVal f i r = (if h then 1 else 0) + ∑ r ∈ W, f r := by
  have he : (∑ r ∈ W, optionVal f i r) = ∑ r ∈ W, f r :=
    sum_congr rfl fun r hr => if_neg (by rintro rfl; contradiction)
  unfold choices
  split
  · rw [sum_insert hi, he]
    simp [optionVal]
  · rw [he, zero_add]

def ticket (i r s : V) : Finset (V × Bool) :=
  insert (i,false) ((if r = i then ∅ else {(r,true)}) ∪
    (if s = i ∨ s = r then ∅ else {(s,true)}))

lemma ticket_prod (i r s : V) (f : V × Bool → ℝ) :
    (∏ j ∈ ticket i r s, f j) = f (i,false) *
      (optionVal (fun j => f (j,true)) i r *
        (if s = r then 1 else optionVal (fun j => f (j,true)) i s)) := by
  by_cases h : r = i <;> by_cases k : s = i <;> by_cases l : s = r <;>
    simp_all [ticket, optionVal]
  left
  rw [prod_union (by simp [l, Ne.symm l]), prod_singleton, prod_singleton]

lemma ticket_mem {i r s : V} {j : V × Bool} (h : j ∈ ticket i r s) :
    j = (i,false) ∨ j.1 ≠ i ∧ j.2 = true := by
  rcases mem_insert.mp h with he|he
  · exact Or.inl he
  right
  rcases mem_union.mp he with hu|hu
  · split at hu
    · simp at hu
    · rw [mem_singleton.mp hu]
      exact ⟨by assumption, rfl⟩
  · split at hu
    · simp at hu
    · rename_i hh
      rw [mem_singleton.mp hu]
      exact ⟨fun h => hh (Or.inl h), rfl⟩

lemma ticket_distinct (i r s : V) :
    Set.InjOn (Prod.fst : V × Bool → V) ↑(ticket i r s) := by
  intro x hx y hy h
  rcases ticket_mem hx with rfl|⟨hx',hx''⟩ <;> rcases ticket_mem hy with rfl|⟨hy',hy''⟩
  · rfl
  · exact (hy' h.symm).elim
  · exact (hx' h).elim
  · exact Prod.ext h (hx''.trans hy''.symm)

lemma ticket_card (i r s : V) : (ticket i r s).card ≤ 3 := by
  unfold ticket
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans ?_) 1)
  split <;> split <;> simp

abbrev Name (V : Type*) := Σ _ : V, V × V
def tickets (g : Name V) := ticket g.1 g.2.1 g.2.2

def names (I : Finset V) (U W : V → Finset V) : Finset (Name V) :=
  I.sigma fun i => U i ×ˢ W i

lemma names_layout (T : Trials X Y m β) (I : Finset V) (U W : V → Finset V) :
    Layout T.atoms (names I U W) tickets 3 (fun _ => True) :=
  ⟨fun _ _ => ticket_card _ _ _, fun _ _ => ticket_distinct _ _ _, fun _ _ _ _ => trivial⟩

omit [DecidableEq V] in
lemma names_sum (I : Finset V) (U W : V → Finset V) (f : Name V → ℝ) :
    ∑ g ∈ names I U W, f g = ∑ i ∈ I, ∑ r ∈ U i, ∑ s ∈ W i, f ⟨i,r,s⟩ := by
  simp only [names, sum_sigma, sum_product]

end
end Heil.Mom
