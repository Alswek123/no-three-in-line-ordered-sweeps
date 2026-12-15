import LargeOffset

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R : Finset (PG F)}

def Spaced (T : Finset F) := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ≠ y+2

theorem spacing (a : ℕ) (h : 3*a ≤ Fintype.card F+2) :
    ∃ T : Finset F, T.card = a ∧ Spaced T := by
  induction a with
  | zero => exact ⟨∅,rfl,by simp [Spaced]⟩
  | succ a ih =>
    obtain ⟨S,hS,hs⟩ := ih (by omega)
    let U := S.image (· + 2)
    let V := S.image (· - 2)
    have n : (S ∪ U ∪ V).card < Fintype.card F := by
      have := card_union_le S U
      have := card_union_le (S ∪ U) V
      have : U.card ≤ S.card := card_image_le
      have : V.card ≤ S.card := card_image_le
      omega
    obtain ⟨t,_,ht⟩ := exists_mem_not_mem_of_card_lt_card
      (show (S ∪ U ∪ V).card < (univ : Finset F).card by simpa using n)
    rw [mem_union,mem_union,not_or,not_or] at ht
    refine ⟨insert t S,by rw [card_insert_of_not_mem ht.1.1,hS],?_⟩
    intro x hx0 y hy0 ne e
    rcases mem_insert.mp hx0 with rfl|hx
    · have m : y ∈ S := (mem_insert.mp hy0).resolve_left ne.symm
      exact ht.1.2 (mem_image.mpr ⟨y,m,e.symm⟩)
    rcases mem_insert.mp hy0 with rfl|hy
    · exact ht.2 (mem_image.mpr ⟨x,hx,sub_eq_of_eq_add e⟩)
    exact hs x hx y hy ne e

theorem spaced_ext (ht : (2:F) ≠ 0) {S : Finset F} (hs : Spaced S) :
    Eligible (conic F) (S.image offset) := by
  constructor
  · intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact two_tangent ht x
  · intro p hp q hq ne l ip iq hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    have xy : x ≠ y := fun e => ne (congrArg _ e)
    rw [odd_conic ht,mem_insert] at hl
    rcases hl with rfl|hl
    · exact infinity_inl _ (inc_swap.mp ip)
    obtain ⟨t,_,rfl⟩ := mem_image.mp hl
    have a := hs x hx y hy xy
    have b := hs y hy x hx xy.symm
    rcases offset_inc.mp ip with e|e <;> rcases offset_inc.mp iq with f|f
    · exact xy (by linear_combination f-e)
    · exact b (by linear_combination e-f)
    · exact a (by linear_combination f-e)
    exact xy (by linear_combination f-e)
  intro p hp q hq r hr pq pr qr
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  obtain ⟨y,_,rfl⟩ := mem_image.mp hq
  obtain ⟨z,_,rfl⟩ := mem_image.mp hr
  exact offset_arc (x:=x) (y:=y) (z:=z) (fun e => pq (congrArg _ e))
    (fun e => pr (congrArg _ e)) (fun e => qr (congrArg _ e))

end Larger

end OddSecants
