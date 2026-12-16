import AxisSums
import AxisMove
import AxisTransport
import FlankMinimum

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

theorem axis_as_sums (h : Odd (Fintype.card F)) :
    AxisTest F d k j ↔ ∃ D : Finset (ZMod (Fintype.card F-1)),D.card=k ∧
      2*d*k+4+4*(evenSums D).card ≤ 2*j+3*k^2+k%2+2*k := by
  constructor
  · rintro ⟨l,A,sec,sa,off,ac,e⟩
    obtain ⟨T,st,axis⟩ := axis_map sec
    have s : A.image T.act ⊆ conic F := by
      intro p hp
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      rw [← st]
      exact mem_image_of_mem _ (sa hz)
    have o : multiplicity (A.image T.act) (zeroAxis F)=0 := by rw [T.multi,axis,off]
    obtain ⟨D,de⟩ := powers_cover s o
    have g := shadow_transport T st off axis
    rw [← de,powers_sum h] at g
    refine ⟨D,?_,by omega⟩
    rw [← (fromPowers_data D).2.2,de,card_image_of_injective _ T.act_inj,ac]
  rintro ⟨D,ds,w⟩
  obtain ⟨s,a,c⟩ := fromPowers_data (F:=F) D
  exact ⟨zeroAxis F,_,axis_sec F,s,a,c.trans ds,by rw [powers_sum h];exact w⟩

end Larger.Inverse

end OddSecants
