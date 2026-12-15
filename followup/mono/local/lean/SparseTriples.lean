import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite implications of sparsity. The vertices may be any type.
    Edges are unordered triples. There is no probability hypothesis. -/
open Finset
namespace SparseTriples
variable {V : Type*} [DecidableEq V]

def Tri (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = 3

def Thin (E : Finset (Finset V)) : Prop :=
  ∀ F ⊆ E, F.Nonempty → 9 * F.card < 5 * (F.biUnion id).card

def front (E : Finset (Finset V)) (U : Finset V) :=
  E.filter fun e => 2 ≤ (e ∩ U).card

def cost (U : Finset V) (x : V) (e : Finset V) : ℕ :=
  if x ∈ e then (e ∩ U).card else 0

def near (E : Finset (Finset V)) (U : Finset V) (x : V) : Finset V :=
  (front E U).biUnion fun e => if x ∈ e then (e ∩ U).erase x else ∅

lemma one_edge {U e : Finset V} (h : e.card = 3) (h2 : 2 ≤ (e ∩ U).card) :
    (∑ x ∈ U, cost U x e) + 5 * (e \ U).card = 9 := by
  have hf : U.filter (fun x => x ∈ e) = e ∩ U := by
    ext x
    simp [and_comm]
  have hh := card_sdiff_add_card_inter e U
  have hv : (∑ x ∈ U, cost U x e) = (e ∩ U).card * (e ∩ U).card := by
    unfold cost
    rw [← sum_filter, hf, sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [hv]
  have hd : (e ∩ U).card = 2 ∨ (e ∩ U).card = 3 := by omega
  rcases hd with z|z <;> rw [z] <;> omega

lemma total {E : Finset (Finset V)} (h : Tri E) (U : Finset V) :
    (∑ x ∈ U, ∑ e ∈ front E U, cost U x e) +
      5 * ∑ e ∈ front E U, (e \ U).card = 9 * (front E U).card := by
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  have hi := sum_eq_card_nsmul (s := front E U)
    (f := fun e => (∑ x ∈ U, cost U x e) + 5 * (e \ U).card)
    (b := 9) (fun e he => one_edge (h e (mem_filter.mp he).1) (mem_filter.mp he).2)
  rw [hi, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

lemma cover (F : Finset (Finset V)) (U : Finset V) :
    (F.biUnion id).card ≤ U.card + ∑ e ∈ F, (e \ U).card := by
  have hs : F.biUnion id ⊆ U ∪ F.biUnion (fun e => e \ U) := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    by_cases h : x ∈ U
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_sdiff.mpr ⟨hx,h⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

lemma cheap {E : Finset (Finset V)} (h : Tri E) (g : Thin E)
    {U : Finset V} (u : U.Nonempty) :
    ∃ x ∈ U, (∑ e ∈ front E U, cost U x e) < 5 := by
  by_contra hn
  have le : ∀ x ∈ U, 5 ≤ ∑ e ∈ front E U, cost U x e := by
    intro x hx
    exact Nat.le_of_not_gt (fun a => hn ⟨x,hx,a⟩)
  have l := sum_le_sum le
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at l
  have t := total h U
  by_cases hem : (front E U).Nonempty
  · have s := g (front E U) (filter_subset _ _) hem
    have r := cover (front E U) U
    omega
  · have z := not_nonempty_iff_eq_empty.mp hem
    obtain ⟨x,hx⟩ := u
    have ll := le x hx
    simp [z] at ll

lemma degree (E : Finset (Finset V)) (h : Tri E)
    (U : Finset V) {x : V} (hx : x ∈ U) :
    3 * (near E U x).card ≤ 2 * ∑ e ∈ front E U, cost U x e := by
  unfold near
  refine (Nat.mul_le_mul_left 3 card_biUnion_le).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum ?_
  intro e he
  unfold cost
  by_cases xmem : x ∈ e
  · rw [if_pos xmem, if_pos xmem, card_erase_of_mem (mem_inter.mpr ⟨xmem,hx⟩)]
    have ht := card_sdiff_add_card_inter e U
    have hv := h e (mem_filter.mp he).1
    omega
  · simp [xmem]

theorem low_vertex {E : Finset (Finset V)} (h : Tri E) (g : Thin E)
    {U : Finset V} (u : U.Nonempty) :
    ∃ x ∈ U, (near E U x).card ≤ 2 := by
  obtain ⟨x,hx,hc⟩ := cheap h g u
  have hd := degree E h U hx
  exact ⟨x,hx,by omega⟩

end SparseTriples
