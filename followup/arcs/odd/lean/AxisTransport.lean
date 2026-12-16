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

theorem tangent_transport (T : Projectivity F) (st : (conic F).image T.act=conic F)
    (x : PG F) : T.pullback.act x ∈ oddSecants (conic F) ↔ x ∈ oddSecants (conic F) := by
  simp only [oddSecants,mem_filter,mem_univ,true_and,← T.multi,st]

theorem exterior_transport (T : Projectivity F) (st : (conic F).image T.act=conic F)
    (p : PG F) : T.act p ∈ exterior F ↔ p ∈ exterior F := by
  have e : (oddSecants (conic F) ∩ linePoints (T.act p)).image T.pullback.act=
      oddSecants (conic F) ∩ linePoints p := by
    ext x
    obtain ⟨y,rfl⟩ := Finite.surjective_of_injective T.pullback.act_inj x
    rw [image_iff _ T.pullback.act_inj,mem_inter,mem_inter,tangent_transport T st,mem_line,
      mem_line,inc_swap (x:=p),inc_swap (x:=T.act p),T.inc]
  rw [ext_mem,ext_mem,← e,card_image_of_injective _ T.pullback.act_inj]

theorem shadow_transport (T : Projectivity F) (st : (conic F).image T.act=conic F)
    (off : multiplicity A l=0) (axis : T.pullback.act x=l) :
    (exterior F ∩ shadow (A.image T.act) x).card ≤ (exterior F ∩ shadow A l).card := by
  have so : multiplicity (A.image T.act) x=0 := by rw [T.multi,axis,off]
  rw [← card_image_of_injective (exterior F ∩ shadow A l) T.act_inj]
  apply card_le_card
  intro p hp
  obtain ⟨he,hp⟩ := mem_inter.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  have g : T.pullback.act y ∈ rays A := by
    rw [mem_rays,tangent_transport T st,← T.multi]
    exact mem_rays.mp hy
  have ne := avoid_ray off g
  have b := mem_inter.mp (axis_mem ne)
  have u : T.act (axisPoint l (T.pullback.act y))=axisPoint x y := by
    apply axis_eq (avoid_ray so hy)
    · rw [mem_line,← T.inc,axis]
      exact mem_line.mp b.1
    rw [mem_line,← T.inc]
    exact mem_line.mp b.2
  rw [← u] at he
  exact mem_image.mpr ⟨_,mem_inter.mpr ⟨(exterior_transport T st _).mp he,
    mem_image_of_mem _ g⟩,u⟩

end Larger.Inverse

end OddSecants
