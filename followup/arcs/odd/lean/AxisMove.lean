import AxisField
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
variable {d j k u v w n y h a b c e : ℕ}

variable {T : Finset F} {s t z : F}

omit [Fintype F] in
theorem invert_hit (t : F) : (invertAt t).act (parab t)=.inr none := by
  change normalize ((invertAt t).f (rep (parab t))) = _
  rw [show rep (parab t)=(t,t^2,1) from rfl]
  have e : (invertAt t).f (t,t^2,1)=(0,1,0) := by
    ext <;> simp [invertAt]
    ring
  rw [e]
  simp [normalize]

omit [Fintype F] in
theorem invert_infinite (t : F) : (invertAt t).act (.inr none)=parab 0 := by
  change normalize ((invertAt t).f (rep (.inr none))) = _
  rw [show rep (.inr none : PG F)=(0,1,0) from rfl]
  simp [invertAt,normalize,parab]

theorem axis_align {p q : PG F} (hp : p ∈ conic F) (hq : q ∈ conic F) (ne : p ≠ q) :
    ∃ T : Projectivity F,(conic F).image T.act=conic F ∧
      Inc (zeroAxis F) (T.act p) ∧ Inc (zeroAxis F) (T.act q) := by
  obtain ⟨U,s,ux⟩ : ∃ U : Projectivity F,(conic F).image U.act=conic F ∧ U.act p=.inr none := by
    rw [conic,mem_insert] at hp
    rcases hp with rfl|hp
    · refine ⟨(invertAt 0).after (invertAt 0),?_,?_⟩
      · rw [show ((invertAt (0:F)).after (invertAt 0)).act =
              (invertAt 0).act ∘ (invertAt 0).act from _root_.funext (fun x => Projectivity.after_act _ _ x),
          ← image_image,invert_preserves,invert_preserves]
      rw [Projectivity.after_act,invert_infinite,invert_hit]
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    exact ⟨_,invert_preserves t,invert_hit t⟩
  have y : U.act q ∈ conic F := by rw [← s];exact mem_image_of_mem _ hq
  rw [conic,mem_insert] at y
  obtain ⟨v,_,vy⟩ := mem_image.mp (y.resolve_left
    (show U.act q ≠ .inr none by rw [← ux];exact U.act_inj.ne ne.symm))
  refine ⟨(invertAt v).after U,?_,?_,?_⟩
  · rw [show ((invertAt v).after U).act=(invertAt v).act ∘ U.act from
          _root_.funext (fun x => Projectivity.after_act _ _ x),← image_image,s,invert_preserves]
  · rw [Projectivity.after_act,ux,invert_infinite,axis_par]
  rw [Projectivity.after_act,← vy,invert_hit]
  exact axis_inf F

theorem axis_map (sec : multiplicity (conic F) l=2) :
    ∃ T : Projectivity F,(conic F).image T.act=conic F ∧ T.pullback.act (zeroAxis F)=l := by
  rw [as_inter] at sec
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < (conic F ∩ linePoints l).card by omega)
  obtain ⟨a,b⟩ := mem_inter.mp hp
  obtain ⟨c,d⟩ := mem_inter.mp hq
  obtain ⟨T,s,w,z⟩ := axis_align a c ne
  exact ⟨T,s,join_eq ne ((T.inc ..).mpr w) ((T.inc ..).mpr z)
    (mem_line.mp b) (mem_line.mp d)⟩

end Larger.Inverse

end OddSecants
