import SparseTriples

/-! A strong list colouring of a sparse family of triples. -/
open Finset
namespace SparseTriples

variable {V K : Type*} [DecidableEq V] [DecidableEq K]

def Respects (E : Finset (Finset V)) (U : Finset V) (f : V → K) : Prop :=
  ∀ e ∈ E, ∀ x ∈ U, x ∈ e → ∀ y ∈ U, y ∈ e → x ≠ y → f x ≠ f y

lemma into_near {E : Finset (Finset V)} {U e : Finset V} {x y : V}
    (he : e ∈ E) (hx : x ∈ U) (xx : x ∈ e) (hy : y ∈ U) (yy : y ∈ e)
    (h : x ≠ y) : y ∈ near E U x := by
  have sub : ({x, y} : Finset V) ⊆ e ∩ U := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_inter.mpr ⟨xx,hx⟩
    · exact mem_inter.mpr ⟨yy,hy⟩
  have hc : 2 ≤ (e ∩ U).card := by
    have a := card_le_card sub
    simpa [h] using a
  refine mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he,hc⟩, ?_⟩
  rw [if_pos xx]
  exact mem_erase.mpr ⟨h.symm,mem_inter.mpr ⟨yy,hy⟩⟩

theorem lists [Nonempty K] {E : Finset (Finset V)} (h : Tri E) (g : Thin E)
    (L : V → Finset K) (U : Finset V) (avail : ∀ v ∈ U, 3 ≤ (L v).card) :
    ∃ f : V → K, (∀ v ∈ U, f v ∈ L v) ∧ Respects E U f := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases emp : U.Nonempty
    · obtain ⟨x,hx,hdeg⟩ := low_vertex h g emp
      obtain ⟨f,hf,proper⟩ := ih _ (erase_ssubset hx)
        (fun v hv => avail v (mem_of_mem_erase hv))
      have used : ((near E U x).image f).card ≤ 2 := card_image_le.trans hdeg
      have free : ∃ c ∈ L x, c ∉ (near E U x).image f := by
        by_contra hn
        have sub : L x ⊆ (near E U x).image f := by
          intro c hc
          by_contra no
          exact hn ⟨c,hc,no⟩
        have := card_le_card sub
        have hh := avail x hx
        omega
      obtain ⟨c,hc,hn⟩ := free
      have blocked : ∀ y ∈ near E U x, c ≠ f y := fun y hy eq =>
        hn (mem_image.mpr ⟨y,hy,eq.symm⟩)
      refine ⟨fun y => if y = x then c else f y, ?_, ?_⟩
      · intro v hv
        by_cases e : v = x
        · subst v
          simpa using hc
        · simpa [e] using hf v (mem_erase.mpr ⟨e,hv⟩)
      · intro t ht u hu ut v hv vt ne
        by_cases eu : u = x
        · subst u
          simpa [ne.symm] using blocked v (into_near ht hx ut hv vt ne)
        by_cases ev : v = x
        · subst v
          simpa [ne] using (blocked u (into_near ht hx vt hu ut ne.symm)).symm
        · simpa [eu,ev] using proper t ht u (mem_erase.mpr ⟨eu,hu⟩)
            ut v (mem_erase.mpr ⟨ev,hv⟩) vt ne
    · have z := not_nonempty_iff_eq_empty.mp emp
      obtain ⟨c⟩ := ‹Nonempty K›
      exact ⟨fun _ => c, by simp [z], by simp [Respects,z]⟩

theorem three {E : Finset (Finset V)} (h : Tri E) (g : Thin E)
    (U : Finset V) : ∃ f : V → Fin 3, Respects E U f := by
  have hh : ∀ _v ∈ U, 3 ≤ (univ : Finset (Fin 3)).card := by
    intro v hv
    decide
  obtain ⟨f,_,hf⟩ := lists h g (fun _ => (univ : Finset (Fin 3))) U hh
  exact ⟨f,hf⟩

#print axioms low_vertex
#print axioms lists
#print axioms three
end SparseTriples
