import AxisField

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
variable {d j k u v w n y h a b c e : ℕ}

variable {T : Finset F} {s t z : F}

theorem finite_ray (ht : (2:F) ≠ 0) (hx : x ∈ rays (T.image parab)) :
    ∃ s ∈ T, ∃ t ∈ T,x=chordLine s t := by
  rcases mem_rays.mp hx with g|⟨w,g⟩
  · obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < multiplicity (T.image parab) x by omega)
    obtain ⟨hp,hi⟩ := mem_filter.mp hp
    obtain ⟨hq,hj⟩ := mem_filter.mp hq
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨t,hv,rfl⟩ := mem_image.mp hq
    exact ⟨s,hs,t,hv,join_eq ne hi hj (chord_left s t) (chord_right s t)⟩
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < multiplicity (T.image parab) x by omega)
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  rw [odd_conic ht,mem_insert] at w
  rcases w with rfl|w
  · exact (infinity_inl _ hi).elim
  obtain ⟨t,_,rfl⟩ := mem_image.mp w
  have f := tangent_inc.mp (inc_swap.mp hi)
  have e : t=s := sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using f))
  exact ⟨s,hs,s,hs,by simp [e,tangent,chordLine,two_mul,sq]⟩

theorem chord_ray (ht : (2:F) ≠ 0) (hs : s ∈ T) (ht' : t ∈ T) :
    chordLine s t ∈ rays (T.image parab) := by
  have sub : T.image parab ⊆ conic F := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ a))
  have hs' : parab s ∈ (T.image parab).filter (Inc (chordLine s t)) :=
    mem_filter.mpr ⟨mem_image_of_mem _ hs,chord_left ..⟩
  have upper := (mult_mono (chordLine s t) sub).trans (arc_conic ht _)
  rw [mem_rays]
  by_cases ne : s=t
  · subst t
    have z : chordLine s s ∈ oddSecants (conic F) := by
      have h : chordLine s s=tangent s := by simp [tangent,chordLine,two_mul,sq]
      rw [h,odd_conic ht]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ s))
    have x := (mult_mono (chordLine s s) sub).trans_eq (tangent_mult ht z)
    have v : 0 < multiplicity (T.image parab) (chordLine s s) := card_pos.mpr ⟨_,hs'⟩
    exact Or.inr ⟨z,by omega⟩
  have ht'' : parab t ∈ (T.image parab).filter (Inc (chordLine s t)) :=
    mem_filter.mpr ⟨mem_image_of_mem _ ht',chord_right ..⟩
  have z : 1 < multiplicity (T.image parab) (chordLine s t) :=
    one_lt_card.mpr ⟨_,hs',_,ht'',parab_inj.ne ne⟩
  exact Or.inl (by omega)

end Larger.Inverse

end OddSecants
