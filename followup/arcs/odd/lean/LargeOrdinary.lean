import LargeDenSquare

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}

def crowded (P : Pencil ι K) (i : ι) (x : K) : Finset ι :=
  if 3 ≤ P.wt (P.mark i x) then (P.through (P.mark i x)).erase i else ∅

def avoid (P : Pencil ι K) (i : ι) := insert i (P.A.biUnion (crowded P i))

theorem avoid_bound (P : Pencil ι K) (i : ι) : (avoid P i).card ≤ 2*(P.single i).card+1 := by
  have h : (P.A.biUnion (crowded P i)).card ≤ 2*(P.single i).card := by
    rw [P.line_cost,mul_sum]
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro x _
    have hi : i ∈ P.through (P.mark i x) := P.through_iff.mpr rfl
    unfold crowded
    split
    · rw [card_erase_of_mem hi]
      change P.wt (P.mark i x)-1 ≤ _
      omega
    simp
  exact (card_insert_le ..).trans (Nat.add_le_add_right h _)

theorem unblocked {i j : ι} (h : j ∉ avoid P i) :
    i ≠ j ∧ ∃ x ∈ P.A, P.val i x = P.val j x ∧
      (P.linesAt x (P.val i x)).card = 2 := by
  have ne : i ≠ j := by rintro rfl;exact h (mem_insert_self ..)
  obtain ⟨x,hx,e⟩ := P.meet ne
  refine ⟨ne,x,hx,e,le_antisymm ?_ (P.two ne e)⟩
  by_contra! t
  apply h
  apply mem_insert_of_mem
  refine mem_biUnion.mpr ⟨x,hx,?_⟩
  rw [crowded,if_pos (show 3 ≤ P.wt (P.mark i x) from t)]
  exact mem_erase.mpr ⟨ne.symm,P.through_iff.mpr e.symm⟩

theorem pick_three {s : Finset ι} {e : ℕ} (hs : 2*e < s.card)
    (h : ∀ i ∈ s,(avoid P i).card ≤ e) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, j ∉ avoid P i ∧ k ∉ avoid P i ∧ k ∉ avoid P j := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  have a := h i hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s \ avoid P i).card by
    have := card_le_card_sdiff_add_card (s:=s) (t:=avoid P i)
    omega)
  obtain ⟨hj,hij⟩ := mem_sdiff.mp hj
  have b := h j hj
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (s \ (avoid P i ∪ avoid P j)).card by
    have := card_le_card_sdiff_add_card (s:=s) (t:=avoid P i ∪ avoid P j)
    have := card_union_le (avoid P i) (avoid P j)
    omega)
  rw [mem_sdiff,mem_union,not_or] at hk
  exact ⟨i,hi,j,hj,k,hk.1,hij,hk.2⟩

end Larger

end OddSecants
