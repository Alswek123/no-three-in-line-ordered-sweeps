import WinParity

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! The strict density test gives an expanding parity boundary. -/
variable {E V : Type*} [DecidableEq V] {D : ℕ} {A : E → Finset V} {s : E → ℝ}

def DenseFree (A : E → Finset V) (D : ℕ) : Prop :=
  ∀ F : Finset E, F.Nonempty → F.card ≤ 8 * D → 9 * F.card < 5 * (F.biUnion A).card

def Expands (A : E → Finset V) (D : ℕ) : Prop :=
  ∀ F : Finset E, F.Nonempty → F.card ≤ 8 * D → 3 * F.card < 5 * (bd A F).card

theorem delta_card (S T : Finset V) :
    (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have h : (S ∆ T) ∪ (S ∩ T) = S ∪ T := by
    ext v
    simp only [mem_union, mem_inter, mem_symmDiff]
    tauto
  have h' : (S ∆ T) ∩ (S ∩ T) = ∅ := by
    ext v
    simp only [mem_symmDiff, mem_inter, not_mem_empty]
    tauto
  have c := card_union_add_card_inter (S ∆ T) (S ∩ T)
  rw [h, h', card_empty] at c
  have c' := card_union_add_card_inter S T
  omega

theorem size_boundary (ha : ∀ i, (A i).card = 3) (F : Finset E) :
    bd A F ⊆ F.biUnion A ∧
    2 * (F.biUnion A).card ≤ (bd A F).card + 3 * F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [bd_insert A hi, biUnion_insert, card_insert_of_not_mem hi]
    constructor
    · intro v hv
      rw [mem_symmDiff] at hv
      rcases hv with h|h
      · exact mem_union_left _ h.1
      · exact mem_union_right _ (ih.1 h.1)
    · have q : (A i ∩ bd A F).card ≤ (A i ∩ F.biUnion A).card := by
        apply card_le_card
        intro v hv
        exact mem_inter.mpr ⟨(mem_inter.mp hv).1, ih.1 (mem_inter.mp hv).2⟩
      have c := delta_card (A i) (bd A F)
      have c' := card_union_add_card_inter (A i) (F.biUnion A)
      have e := ha i
      omega

theorem expanding (ha : ∀ i, (A i).card = 3) (h : DenseFree A D) :
    Expands A D := by
  intro F hf hd
  have h1 := h F hf hd
  have h2 := (size_boundary ha F).2
  omega

theorem short_of_small (h : Expands A D) (F : Finset E) (hf : F.card ≤ 8*D)
    (hb : (bd A F).card ≤ 2*D) : F.card ≤ 4*D := by
  by_cases hn : F.Nonempty
  · have := h F hn hf
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    omega

theorem short_unique (h : Expands A D) {F G : Finset E} (hf : F.card ≤ 4*D)
    (hg : G.card ≤ 4*D) (hb : bd A F = bd A G) : F = G := by
  classical
  by_contra hne
  have h1 := delta_le F G
  have h2 := h (F ∆ G) (symmDiff_nonempty.mpr hne) (by omega)
  rw [bd_delta, hb, symmDiff_eq_empty.mpr rfl, card_empty] at h2
  omega

end Bundles
end Reveal
