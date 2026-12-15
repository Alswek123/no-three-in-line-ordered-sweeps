import DivForce
import DivMove
import DivPeriods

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
variable {n : ℕ}


theorem Exchange.tangent_line (H : Exchange n A B l) (ht : (2:F) ≠ 0) (hn : 3 ≤ n) :
    l ∈ oddSecants (conic F) := by
  have m : l ∈ oddSecants (conic F \ A) ∩ oddSecants B := by rw [H.common];simp
  have n : l ∉ oddSecants A := by
    rw [oddSecants,mem_filter,as_inter,disjoint_iff_inter_eq_empty.mp (H.excludes ht hn),card_empty]
    simp
  have y := (mem_inter.mp m).1
  rw [arc_remove H.sub,linear,mem_symmDiff] at y
  tauto

theorem Exchange.normalize (H : Exchange n A B l) (ht : (2:F) ≠ 0) (hn : 3 ≤ n) :
    ∃ A B : Finset (PG F), Exchange n A B (infinity F) := by
  have h := H.tangent_line ht hn
  rw [odd_conic ht,mem_insert] at h
  rcases h with rfl|e
  · exact ⟨_,_,H⟩
  obtain ⟨t,_,rfl⟩ := mem_image.mp e
  exact ⟨_,_,H.move (invertAt t) (invert_preserves t) (invert_axis t)⟩

theorem chart_exchange (H : Exchange n A B (infinity F)) (ht : (2:F) ≠ 0) (hn : 3 ≤ n) :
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
      · exact (disjoint_left.mp (H.excludes ht hn) h (mem_line.mpr (infinity_inr _))).elim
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

theorem Exchange.divisor (H : Exchange n A B l) (ht : (2:F) ≠ 0) (hn : 3 ≤ n) (od : Odd n) : n ∣ Fintype.card F := by
  obtain ⟨C,D,G⟩ := H.normalize ht hn
  obtain ⟨U,V,rfl,rfl⟩ := chart_exchange G ht hn
  have uc := G.ac
  have vc := G.bc
  rw [card_image_of_injective _ parab_inj] at uc
  rw [card_image_of_injective _ direction_inj] at vc
  have e (m : F) (hm : m ∈ V) : centre U m := by
    apply (sign_iff ht U m).mp
    intro b
    have w := pencil_in G.col (by rw [G.bc];exact od) (mem_image_of_mem direction hm)
    have n : infinity F ≠ affine (some m,b) := by
      intro r
      obtain ⟨v,z⟩ := aff_point (some m,b)
      exact infinity_inl v (r.symm ▸ z)
    exact G.sign (w (by rw [mem_line,inc_swap];simp [direction])) n
  rw [← uc]
  exact divisor_from_centres (by omega) (uc.trans vc.symm) e

end Larger.Inverse

end OddSecants
