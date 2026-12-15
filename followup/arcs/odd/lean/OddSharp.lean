import OddParabola

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The only odd secants of the construction are among the nonzero
horizontal translates and the tangents of nonzero finite slope. -/
theorem example_upper (h : Odd (Fintype.card F)) :
    (oddSecants (exampleSet F)).card ≤ 2 * Fintype.card F - 2 := by
  let a := (univ : Finset F).erase 0
  let r : F → PG F := fun b => affine (some 0,b)
  let s : F → PG F := fun m => affine (some m,tangentAt m)
  have ha : a.card = Fintype.card F - 1 := by
    unfold a
    rw [card_erase_of_mem (mem_univ _),card_univ]
  have hc : oddSecants (exampleSet F) ⊆ a.image r ∪ a.image s := by
    intro l hl
    have ho := (mem_filter.mp hl).2
    have hu := mem_univ l
    rw [← all_lines] at hu
    rcases mem_insert.mp hu with e|e
    · subst l
      exact False.elim (infinity_even ho)
    obtain ⟨⟨_|m,b⟩,_,rfl⟩ := mem_image.mp e
    · exact False.elim (vertical_even b ho)
    by_cases hm : m = 0
    · subst m
      have nz := (horizontal_odd (odd_char h) b).mp ho
      exact mem_union.mpr (.inl (mem_image.mpr ⟨b,mem_erase.mpr ⟨nz,mem_univ _⟩,rfl⟩))
    have he := (slope_odd (odd_char h) m b hm).mp ho
    subst b
    exact mem_union.mpr (.inr (mem_image.mpr ⟨m,mem_erase.mpr ⟨hm,mem_univ _⟩,rfl⟩))
  refine (card_le_card hc).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (card_image_le (s := a) (f := r)) (card_image_le (s := a) (f := s))).trans ?_
  omega

theorem example_exact (h : Odd (Fintype.card F)) :
    (oddSecants (exampleSet F)).card = 2 * Fintype.card F - 2 :=
  le_antisymm (example_upper h) (projective_lower h _ example_size)

/-- Sharp minimum in the odd-secant formulation. -/
theorem odd_secants_minimum (h : Odd (Fintype.card F)) :
    IsLeast {k : ℕ | ∃ S : Finset (PG F), S.card = Fintype.card F + 2 ∧
      (oddSecants S).card = k} (2*Fintype.card F-2) := by
  refine ⟨⟨exampleSet F,example_size,example_exact h⟩,?_⟩
  rintro k ⟨S,hS,rfl⟩
  exact projective_lower h S hS

end OddSecants
