import SparseTriples

/-! A reduction that removes one edge with two private vertices, or a
    two-edge path with a private vertex on each edge. -/
open Finset
namespace SparseTriples
variable {V : Type*} [DecidableEq V]

def star (E : Finset (Finset V)) (x : V) : Finset (Finset V) := E.filter (x ∈ ·)

def core (E : Finset (Finset V)) : Finset V :=
  (E.biUnion id).filter fun x => 2 ≤ (star E x).card

theorem private_star {E : Finset (Finset V)} {x : V} {e : Finset V}
    (he : e ∈ E) (hx : x ∈ e) (hn : x ∉ core E) : star E x = {e} := by
  have h₁ : e ∈ star E x := mem_filter.mpr ⟨he,hx⟩
  have h₂ : (star E x).card < 2 := Nat.lt_of_not_ge (fun h =>
    hn (mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,he,hx⟩,h⟩))
  have h₃ : (star E x).Nonempty := ⟨e,h₁⟩
  obtain ⟨f,hf⟩ := card_eq_one.mp (show (star E x).card = 1 by
    have := card_pos.mpr h₃
    omega)
  rw [hf] at h₁
  rw [mem_singleton.mp h₁,hf]

theorem reduce_family {E : Finset (Finset V)} (h : Tri E) (g : Thin E)
    (ne : E.Nonempty) :
    (∃ e ∈ E, 2 ≤ (e \ core E).card) ∨
    (∃ x ∈ core E, (star E x).card = 2 ∧
      ∀ e ∈ star E x, (e \ core E).card = 1) := by
  by_cases small : ∃ e ∈ E, 2 ≤ (e \ core E).card
  · exact Or.inl small
  right
  have cnt (e : Finset V) (he : e ∈ E) : 2 ≤ (e ∩ core E).card := by
    have hh := card_sdiff_add_card_inter e (core E)
    have h₁ := h e he
    have h₂ : ¬ 2 ≤ (e \ core E).card := fun h₃ => small ⟨e,he,h₃⟩
    omega
  have hcore : (core E).Nonempty := by
    obtain ⟨e,he⟩ := ne
    have hl := cnt e he
    have hu := card_le_card (inter_subset_right (s₁ := e) (s₂ := core E))
    exact card_pos.mp (by omega)
  have ff : front E (core E) = E := filter_true_of_mem cnt
  obtain ⟨x,hx,hs⟩ := cheap h g hcore
  rw [ff] at hs
  have ha : 2 ≤ (star E x).card := (mem_filter.mp hx).2
  have hsum : (∑ e ∈ star E x, (e ∩ core E).card) < 5 := by
    unfold star
    rw [sum_filter]
    exact hs
  have hle (e : Finset V) (he : e ∈ star E x) := cnt e (mem_filter.mp he).1
  have lo : (∑ _ ∈ star E x, 2) ≤ ∑ e ∈ star E x, (e ∩ core E).card :=
    sum_le_sum hle
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at lo
  have two : (star E x).card = 2 := by omega
  refine ⟨x,hx,two,?_⟩
  intro e he
  have hl := hle e he
  have ht := h e (mem_filter.mp he).1
  have hh := card_sdiff_add_card_inter e (core E)
  have r : (∑ _ ∈ (star E x).erase e, 2) ≤
      ∑ f ∈ (star E x).erase e, (f ∩ core E).card :=
    sum_le_sum (fun f hf => hle f (mem_of_mem_erase hf))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem he] at r
  rw [← add_sum_erase _ (fun f => (f ∩ core E).card) he] at hsum
  omega

end SparseTriples
