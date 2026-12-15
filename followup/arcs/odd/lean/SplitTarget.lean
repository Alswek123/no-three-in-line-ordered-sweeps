import SplitCharacteristic
import SplitBuild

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

theorem Hub.realize (H : Hub A B l) (ht : (2:F) ≠ 0) :
    ∃ T : Finset (PG F), T.card=Fintype.card F+1 ∧
      (oddSecants T).card=7*Fintype.card F-9 := by
  have v := arc_deletion ht A
  rw [inter_eq_right.mpr H.sub,H.ac] at v
  have m := delta_size (oddSecants (conic F \ A)) (oddSecants B)
  rw [← linear,H.common,card_singleton,axis_three H.bc H.col] at m
  have dis : Disjoint (conic F \ A) B := H.off.mono_left sdiff_subset
  have i := delta_size (conic F \ A) B
  rw [disjoint_iff_inter_eq_empty.mp dis,card_empty,H.bc] at i
  have c := card_sdiff_add_card_eq_card H.sub
  rw [H.ac,conic_size] at c
  norm_num at v
  exact ⟨(conic F \ A) ∆ B,by omega,by omega⟩

theorem upper_three (h : Odd (Fintype.card F)) (ch : (3:F)=0) :
    ∃ S : Finset (PG F), S.card=7*Fintype.card F-9 ∧
      (oddSecants S).card=Fintype.card F+1 := by
  obtain ⟨U,u,v⟩ := in_three (odd_char h) ch
  obtain ⟨T,t,e⟩ := (hub_directions (odd_char h) U U u u v).realize (odd_char h)
  have et : Even T.card := by rw [Nat.even_iff,t];rw [Nat.odd_iff] at h;omega
  exact ⟨oddSecants T,e,by rw [inverse h et,t]⟩

theorem lower_seven (hq : 8465 ≤ Fintype.card F) (h : Odd (Fintype.card F))
    (S : Finset (PG F)) (sz : S.card=7*Fintype.card F-9) :
    Fintype.card F+1 ≤ (oddSecants S).card ∧
      ((oddSecants S).card < Fintype.card F+5 → (3:F)=0) := by
  have q : Wide (6+2) (Fintype.card F) := by unfold Wide;norm_num;omega
  have es : Even S.card := by rw [Nat.even_iff];rw [Nat.odd_iff] at h;omega
  have z : S.card+3^2+3%2=Fintype.card F+1+6*Fintype.card F := by norm_num;omega
  have g := inverse_bound (d:=6) (a:=3) (by decide) (by decide) q h (by decide) S es z
  refine ⟨by omega,?_⟩
  intro low
  have m := even_mod S es
  have o : (oddSecants S).card=Fintype.card F+1 := by
    rw [Nat.mul_mod] at m
    rw [Nat.odd_iff] at h
    rcases (show Fintype.card F%4=1 ∨ Fintype.card F%4=3 by omega) with hf|hf
    · rw [hf] at m
      omega
    rw [hf] at m
    omega
  obtain ⟨R,r,k,_,w⟩ := extract (d:=6) (a:=3) (by decide) (by decide) q h
    (by decide) S es z (by omega)
  obtain ⟨A,B,l,H⟩ := hub_of_six h R r k (by omega)
  exact H.characteristic (odd_char h)

end Larger.Inverse

end OddSecants
