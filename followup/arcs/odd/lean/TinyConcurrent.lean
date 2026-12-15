import TinyVertical

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}
variable {a c d e r : PG F}

theorem Sides.nonconcurrent (h : Sides S a c d) : Frame a c d := by
  intro p pa pc pd
  have outside : p ∉ S := fun hp =>
    disjoint_left.mp h.ab0 (pts_mem.mpr ⟨hp,pa⟩) (pts_mem.mpr ⟨hp,pc⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pts S d).card by rw [h.cd'];decide)
  have px : p ≠ x := by rintro rfl;exact outside (pts_mem.mp hx).1
  obtain ⟨T,P,X⟩ := axes_map px
  have de : T.pullback.act (infinity F) = d := by
    apply unique px
    · rw [inc_swap,T.inc,P];simp [V]
    · rw [inc_swap,T.inc,X];simp [H]
    exact inc_swap.mp pd
    exact inc_swap.mp (pts_mem.mp hx).2
  have col {l} (pl : Inc l p) (ld : l ≠ d) : ∃ u, T.pullback.act (upright u) = l := by
    obtain ⟨r,w⟩ := Finite.surjective_of_injective T.pullback.act_inj l
    have pv : Inc r (V F) := by rw [← P,← T.inc,w];exact pl
    obtain ⟨u,rfl⟩ := choice_inf r pv (fun j => ld (by rw [← w,j,de]))
    exact ⟨u,w⟩
  obtain ⟨u,hu⟩ := col pa h.ad
  obtain ⟨v,hv⟩ := col pc h.cd
  have vu : v-u ≠ 0 := sub_ne_zero.mpr (by intro eq;subst v;exact h.ac (hu.symm.trans hv))
  have off (l : PG F) : V F ∉ (pts S l).image T.act := by
    rw [← P,image_iff _ T.act_inj]
    exact fun k => outside (pts_mem.mp k).1
  obtain ⟨A,ha,eA⟩ := param_vert T h.ca u hu (off a)
  obtain ⟨B,hb,eB⟩ := param_vert T h.cc v hv (off c)
  obtain ⟨D,hd,eD⟩ := param_inf T h.cd' de (off d)
  apply three_shifts h.q A (D.image (fun z => (v-u)*z)) (univ \ B) ha
    (by rw [card_image_of_injective _ (fun _ _ => mul_left_cancel₀ vu),hd])
    (by rw [card_sdiff (subset_univ _),card_univ,h.q,hb])
  intro b bw y ya
  obtain ⟨z,hz,rfl⟩ := mem_image.mp bw
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro k
  apply h.no_image T (l:=line z (y-z*u))
    (eA.symm ▸ mem_image_of_mem (atX u) ya)
    (eB.symm ▸ mem_image_of_mem (atX v) k)
    (eD.symm ▸ mem_image_of_mem far hz)
  · simp [line,atX,intercept]
  · simp [line,atX,intercept];ring
  simp [line,far]

end Small

end OddSecants
