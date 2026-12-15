import TripleColour
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-! Turn the local counting hypothesis on integer grid points into
    three colours and a subset avoiding every collinear triple. -/
open Finset
namespace SparseTriples

variable {V : Type*}

lemma small_fibre (A : Finset V) (f : V → Fin 3) :
    ∃ c : Fin 3, 3 * (A.filter fun x => f x = c).card ≤ A.card := by
  have eq : ∑ c : Fin 3, (A.filter fun x => f x = c).card = A.card := by
    have aux : ∀ c : Fin 3, (A.filter fun x => f x = c).card =
        ∑ x ∈ A, if f x = c then (1 : ℕ) else 0 := by
      intro c
      rw [← sum_filter]
      simp
    simp_rw [aux]
    rw [sum_comm]
    simp
  by_contra hn
  have le : ∀ c ∈ (univ : Finset (Fin 3)), A.card + 1 ≤
      3 * (A.filter fun x => f x = c).card :=
    fun c _ => Nat.lt_of_not_ge (fun h => hn ⟨c,h⟩)
  have l := sum_le_sum le
  rw [← mul_sum, eq, sum_const, nsmul_eq_mul, Nat.cast_id,
      card_univ, Fintype.card_fin] at l
  omega

lemma missing {E : Finset (Finset V)} {U : Finset V} {f : V → Fin 3}
    (h : Tri E) (proper : Respects E U f) (c : Fin 3) :
    ∀ e ∈ E, ¬ e ⊆ U.filter (fun x => f x ≠ c) := by
  intro e he sub
  have hi : Set.InjOn f ↑e := by
    intro x hx y hy eq
    by_contra hn
    exact proper e he x (mem_filter.mp (sub hx)).1 hx y
      (mem_filter.mp (sub hy)).1 hy hn eq
  have hs : e.image f ⊆ (univ : Finset (Fin 3)).erase c := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨(mem_filter.mp (sub hx)).2,mem_univ _⟩
  have le := card_le_card hs
  rw [card_image_of_injOn hi,h e he,card_erase_of_mem (mem_univ c),
      card_univ,Fintype.card_fin] at le
  omega

abbrev Site := ℤ × ℤ

def determinant (a b c : Site) : ℤ :=
  (b.1 - a.1)*(c.2 - a.2) - (c.1 - a.1)*(b.2 - a.2)

def legal (U : Finset Site) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c → determinant a b c ≠ 0

def bad (e : Finset Site) : Prop :=
  e.card = 3 ∧ ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ determinant a b c = 0

noncomputable section
open scoped Classical in
def triples (U : Finset Site) : Finset (Finset Site) := U.powerset.filter bad

def Few (U : Finset Site) : Prop :=
  ∀ A ⊆ U, A.Nonempty → 9 * (triples A).card < 5 * A.card

lemma spec {U e : Finset Site} : e ∈ triples U ↔ e ⊆ U ∧ bad e := by
  classical
  simp only [triples,mem_filter,mem_powerset]

lemma size_three (U : Finset Site) : Tri (triples U) :=
  fun _ h => (spec.mp h).2.1

lemma few_thin {U : Finset Site} (h : Few U) : Thin (triples U) := by
  intro F sub pos
  have hin : F.biUnion id ⊆ U := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact (spec.mp (sub he)).1 hx
  have sb : F ⊆ triples (F.biUnion id) := by
    intro e he
    exact spec.mpr ⟨fun x hx => mem_biUnion.mpr ⟨e,he,hx⟩, (spec.mp (sub he)).2⟩
  obtain ⟨e,he⟩ := pos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [size_three U e (sub he)]; decide)
  have ne : (F.biUnion id).Nonempty := ⟨x,mem_biUnion.mpr ⟨e,he,hx⟩⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card sb)) (h _ hin ne)

theorem delete_colour {U : Finset Site} (h : Few U) :
    ∃ f : Site → Fin 3, Respects (triples U) U f ∧
      ∀ c : Fin 3, legal (U.filter fun x => f x ≠ c) := by
  obtain ⟨f,hf⟩ := three (size_three U) (few_thin h) U
  refine ⟨f,hf,?_⟩
  intro i a ha b hb c hc ab ac bc eq
  let e : Finset Site := {a,b,c}
  have sub : e ⊆ U.filter (fun x => f x ≠ i) := by
    intro x hx
    simp only [e,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
  have he : e ∈ triples U := by
    refine spec.mpr ⟨sub.trans (filter_subset _ _), ?_, a, ?_, b, ?_, c, ?_, ab,ac,bc,eq⟩
    all_goals simp [e,ab,ac,bc]
  exact missing (size_three U) hf i e he sub

theorem two_thirds {U : Finset Site} (h : Few U) :
    ∃ T ⊆ U, legal T ∧ 2 * U.card ≤ 3 * T.card := by
  obtain ⟨f,_,hf⟩ := delete_colour h
  obtain ⟨c,hc⟩ := small_fibre U f
  refine ⟨_,filter_subset _ _,hf c,?_⟩
  have cover : U ⊆ (U.filter fun x => f x = c) ∪ (U.filter fun x => f x ≠ c) := by
    intro x hx
    by_cases eq : f x = c
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,eq⟩)
  have t := (card_le_card cover).trans (card_union_le _ _)
  omega

#print axioms delete_colour
#print axioms two_thirds
end
end SparseTriples
