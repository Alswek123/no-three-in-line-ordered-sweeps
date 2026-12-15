import SplitLoss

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

def invertAt (t : F) : Projectivity F where
  f v := (v.1-t*v.2.2,v.2.2,v.2.1-2*t*v.1+t^2*v.2.2)
  inj := by
    rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hx,rfl,hy⟩ := h
    have e : x=a := by linear_combination hx
    exact ⟨e,by linear_combination hy+2*t*hx,rfl⟩
  scale := by
    rintro k ⟨x,y,z⟩
    ext <;> simp <;> ring
  add := by
    rintro ⟨x,y,z⟩ ⟨p,q,r⟩
    ext <;> simp <;> ring

theorem invert_preserves (t : F) : (conic F).image (invertAt t).act=conic F := by
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ (invertAt t).act_inj])
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨k,_,e⟩ := (invertAt t).act_scale p
  rw [on_conic] at hp ⊢
  rw [e]
  simp [invertAt]
  linear_combination k^2*hp

theorem invert_axis (t : F) : (invertAt t).pullback.act (infinity F)=tangent t := by
  apply equation_unique (F:=F)
  ext p
  rw [mem_line,mem_line,Projectivity.inc]
  obtain ⟨k,hk,e⟩ := (invertAt t).act_scale p
  rw [Inc,e,tangent,affine,inc_normalize (coef_ne _)]
  rw [show rep (infinity F) = ((0,0,1) : Vec F) from rfl]
  simp [pairing,invertAt,coefficients,hk]
  constructor <;> intro h <;> linear_combination h

theorem Hub.move (H : Hub A B l) (T : Projectivity F)
    (stable : (conic F).image T.act=conic F) {v : PG F} (axis : T.pullback.act v=l) :
    Hub (A.image T.act) (B.image T.act) v := by
  have g (p : PG F) : T.act p ∈ conic F ↔ p ∈ conic F := by
    calc
      _ ↔ T.act p ∈ (conic F).image T.act := by rw [stable]
      _ ↔ _ := image_iff _ T.act_inj
  refine ⟨?_,(card_image_of_injective _ T.act_inj).trans H.ac,?_,
    (card_image_of_injective _ T.act_inj).trans H.bc,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (g p).mpr (H.sub hp)
  · apply disjoint_left.mpr
    intro x hx hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact disjoint_left.mp H.off ((g p).mp hx) hp
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [mem_line,← T.inc,axis]
    exact mem_line.mp (H.col hp)
  have e : conic F \ A.image T.act=(conic F \ A).image T.act := by
    ext x
    obtain ⟨p,rfl⟩ := Finite.surjective_of_injective T.act_inj x
    rw [mem_sdiff,g,image_iff _ T.act_inj,image_iff _ T.act_inj,mem_sdiff]
  rw [e]
  ext j
  have b := congrArg (fun s : Finset (PG F) => T.pullback.act j ∈ s) H.common
  simp only [mem_inter,oddSecants,mem_filter,mem_univ,true_and,mem_singleton,← axis,
    T.pullback.act_inj.eq_iff,eq_iff_iff,T.multi] at b ⊢
  exact b

end Larger.Inverse

end OddSecants
