import DivLoss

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


theorem Exchange.move (H : Exchange n A B l) (T : Projectivity F)
    (stable : (conic F).image T.act=conic F) {v : PG F} (axis : T.pullback.act v=l) :
    Exchange n (A.image T.act) (B.image T.act) v := by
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
