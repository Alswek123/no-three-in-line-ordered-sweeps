import SplitForce
import SplitChange

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}
variable {D : Finset (PG F)}

theorem Hub.tangent_line (H : Hub A B l) (ht : (2:F) ≠ 0) :
    l ∈ oddSecants (conic F) := by
  have m : l ∈ oddSecants (conic F \ A) ∩ oddSecants B := by rw [H.common];simp
  have n : l ∉ oddSecants A := by
    rw [oddSecants,mem_filter,as_inter,disjoint_iff_inter_eq_empty.mp (H.excludes ht),card_empty]
    simp
  have y := (mem_inter.mp m).1
  rw [arc_remove H.sub,linear,mem_symmDiff] at y
  tauto

theorem Hub.normalize (H : Hub A B l) (ht : (2:F) ≠ 0) :
    ∃ A B : Finset (PG F), Hub A B (infinity F) := by
  have h := H.tangent_line ht
  rw [odd_conic ht,mem_insert] at h
  rcases h with rfl|e
  · exact ⟨_,_,H⟩
  obtain ⟨t,_,rfl⟩ := mem_image.mp e
  exact ⟨_,_,H.move (invertAt t) (invert_preserves t) (invert_axis t)⟩

def direction (m : F) : PG F := .inr (some m)

omit [Field F] [Fintype F] in
theorem direction_inj : Function.Injective (direction (F:=F)) :=
  fun _ _ e => Option.some.inj (Sum.inr.inj e)

theorem chart_hub (H : Hub A B (infinity F)) (ht : (2:F) ≠ 0) :
    ∃ U V : Finset F, A=U.image parab ∧ B=V.image direction := by
  let U := univ.filter (fun x : F => parab x ∈ A)
  let V := univ.filter (fun m : F => direction m ∈ B)
  refine ⟨U,V,?_,?_⟩
  · ext p
    constructor
    · intro h
      have c := H.sub h
      rw [conic,mem_insert] at c
      rcases c with rfl|d
      · exact (disjoint_left.mp (H.excludes ht) h (mem_line.mpr (infinity_inr _))).elim
      obtain ⟨x,_,rfl⟩ := mem_image.mp d
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    intro h
    obtain ⟨x,s,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp s).2
  ext p
  constructor
  · intro h
    have b := mem_line.mp (H.col h)
    rcases p with v|(_|m)
    · exact (infinity_inl v b).elim
    · exact (disjoint_left.mp H.off (by simp [conic]) h).elim
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  intro h
  obtain ⟨m,s,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp s).2

end Larger.Inverse

end OddSecants
