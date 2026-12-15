import TinyConcurrent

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

omit [Fintype F] in
theorem axes_eq (p : PG F) :
    (Inc (upright 0) p ↔ (rep p).1 = 0) ∧ (Inc (line 0 0) p ↔ (rep p).2.1 = 0) ∧
    (Inc (infinity F) p ↔ (rep p).2.2 = 0) := by
  rcases p with ⟨x,y⟩|(_|t) <;> simp [upright,line,intercept,rep,eq_comm]

theorem frame_eq (h : Frame a c d) :
    (frame h).pullback.act (upright 0) = a ∧
    (frame h).pullback.act (line 0 0) = c ∧
    (frame h).pullback.act (infinity F) = d := by
  refine ⟨?_,?_,?_⟩ <;> apply equation_unique <;> ext p <;>
    rw [mem_line,mem_line,Projectivity.inc] <;>
    obtain ⟨u,hu,he⟩ := (frame h).act_scale p
  · rw [(axes_eq _).1,he]
    change u * pairing (rep a) (rep p) = 0 ↔ _
    rw [mul_eq_zero,or_iff_right hu];rfl
  · rw [(axes_eq _).2.1,he]
    change u * pairing (rep c) (rep p) = 0 ↔ _
    rw [mul_eq_zero,or_iff_right hu];rfl
  rw [(axes_eq _).2.2,he]
  change u * pairing (rep d) (rep p) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right hu];rfl

theorem off_side (T : Projectivity F) (dis : Disjoint (pts S a) (pts S c))
    (e : T.pullback.act l = c) (i : Inc l p) :
    p ∉ (pts S a).image T.act := by
  intro u
  obtain ⟨x,hx,rfl⟩ := mem_image.mp u
  rw [← T.inc,e] at i
  exact disjoint_left.mp dis hx (pts_mem.mpr ⟨(pts_mem.mp hx).1,i⟩)

end Small

end OddSecants
