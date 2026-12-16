import AxisRays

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

theorem pole_ext (h : Odd (Fintype.card F)) (hz : z ≠ 0) :
    poleAt z ∈ exterior F ↔ ∃ u : F,u*u=z := by
  have ht := odd_char h
  rw [ext_mem]
  constructor
  · intro v
    obtain ⟨l,hc⟩ := card_pos.mp (show 0 <
      (oddSecants (conic F) ∩ linePoints (poleAt z)).card by omega)
    rw [mem_inter,odd_conic ht,mem_insert,mem_line] at hc
    rcases hc with ⟨rfl|c,w⟩
    · exact (infinity_inl _ (inc_swap.mp w)).elim
    obtain ⟨t,_,rfl⟩ := mem_image.mp c
    exact ⟨t,by simpa [sq] using tangent_inc.mp w⟩
  rintro ⟨u,rfl⟩
  have a : poleAt (u*u) ∉ conic F := by simp [poleAt,conic,parab,hz]
  have i := parity (conic F) (linePoints (poleAt (u*u)))
  rw [pinned,if_neg a,conic_size,inter_comm,add_zero] at i
  have b := conic_sparse ht (poleAt (u*u))
  have c : tangent u ∈ oddSecants (conic F) ∩ linePoints (poleAt (u*u)) := by
    rw [odd_conic ht,mem_inter,mem_line,poleAt,tangent_inc]
    exact ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),by simp [sq]⟩
  have d := card_pos.mpr (show (oddSecants (conic F) ∩ linePoints (poleAt (u*u))).Nonempty
    from ⟨_,c⟩)
  rw [Nat.odd_iff] at h
  omega

theorem shadow_products (ht : (2:F) ≠ 0) (T : Finset F) :
    shadow (T.image parab) (zeroAxis F) = (image₂ (· * ·) T T).image poleAt := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨s,hs,t,hj,rfl⟩ := finite_ray ht hx
    rw [chord_hit]
    exact mem_image_of_mem _ (mem_image₂.mpr ⟨_,hs,_,hj,rfl⟩)
  intro hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  obtain ⟨s,hs,t,hj,rfl⟩ := mem_image₂.mp hz
  exact mem_image.mpr ⟨_,chord_ray ht hs hj,chord_hit ..⟩

end Larger.Inverse

end OddSecants
