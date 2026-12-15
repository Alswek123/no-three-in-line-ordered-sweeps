import DivLoss
import DivSubspace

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


theorem exchange_directions (od : Odd n) (ht : (2:F) ≠ 0) (U V : Finset F) (uc : U.card=n) (vc : V.card=n)
    (rule : ∀ m ∈ V,centre U m) :
    Exchange n (U.image parab) (V.image direction) (infinity F) := by
  have sub : U.image parab ⊆ conic F := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have onl : V.image direction ⊆ linePoints (infinity F) := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    simp [mem_line,direction]
  have bc := (card_image_of_injective _ direction_inj).trans vc
  refine ⟨sub,(card_image_of_injective _ parab_inj).trans uc,?_,bc,onl,?_⟩
  · apply disjoint_left.mpr
    intro x hx hv
    obtain ⟨m,_,rfl⟩ := mem_image.mp hv
    simp [conic,direction,parab] at hx
  ext l
  rw [mem_inter,mem_singleton,arc_remove sub,linear,mem_symmDiff]
  constructor
  · rintro ⟨a,b⟩
    rcases line_cases l with rfl|⟨⟨s,y⟩,rfl⟩
    · rfl
    have pos : 0 < multiplicity (V.image direction) (affine (s,y)) := by
      rw [oddSecants,mem_filter,Nat.odd_iff] at b
      omega
    obtain ⟨p,hp⟩ := card_pos.mp
      (pos : 0 < ((V.image direction).filter (Inc (affine (s,y)))).card)
    obtain ⟨t,x⟩ := mem_filter.mp hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp t
    rw [direction,affine_inf] at x
    change s=some m at x
    subst s
    have z := (sign_iff ht U m).mpr (rule m hm) y
    tauto
  rintro rfl
  have a : infinity F ∈ oddSecants (conic F) := by rw [odd_conic ht];simp
  have no : infinity F ∉ oddSecants (U.image parab) := by
    have v : Disjoint (U.image parab) (linePoints (infinity F)) := by
      apply disjoint_left.mpr
      intro p hp t
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      exact infinity_inl _ (mem_line.mp t)
    rw [oddSecants,mem_filter,as_inter,disjoint_iff_inter_eq_empty.mp v,card_empty]
    simp
  refine ⟨Or.inl ⟨a,no⟩,?_⟩
  rw [oddSecants,mem_filter,and_iff_right (mem_univ _),on_axis onl,bc]
  exact od

theorem Exchange.realize (H : Exchange n A B l) (ht : (2:F) ≠ 0) (od : Odd n) :
    ∃ T : Finset (PG F), T.card=Fintype.card F+1 ∧
      (oddSecants T).card+n^2=(2*n+1)*Fintype.card F := by
  have v := arc_deletion ht A
  rw [inter_eq_right.mpr H.sub,H.ac] at v
  have m := delta_size (oddSecants (conic F \ A)) (oddSecants B)
  rw [← linear,H.common,card_singleton,axis_odd (by rw [H.bc];exact od) H.col,H.bc] at m
  have dis : Disjoint (conic F \ A) B := H.off.mono_left sdiff_subset
  have i := delta_size (conic F \ A) B
  rw [disjoint_iff_inter_eq_empty.mp dis,card_empty,H.bc] at i
  have c := card_sdiff_add_card_eq_card H.sub
  rw [H.ac,conic_size] at c
  have z : (oddSecants ((conic F \ A) ∆ B)).card+n^2=(2*n+1)*Fintype.card F := by
    nlinarith only [v,m]
  exact ⟨(conic F \ A) ∆ B,by omega,z⟩

theorem additive_realize (h : Odd (Fintype.card F)) (od : Odd n) (dvd : n ∣ Fintype.card F) :
    ∃ S : Finset (PG F), S.card=(2*n+1)*Fintype.card F-n^2 ∧
      (oddSecants S).card=Fintype.card F+1 := by
  have ht := odd_char h
  obtain ⟨U,u,v⟩ := additive_centres ht dvd
  obtain ⟨T,t,e⟩ := (exchange_directions od ht U U u u v).realize ht od
  have et : Even T.card := by rw [Nat.even_iff,t];rw [Nat.odd_iff] at h;omega
  exact ⟨oddSecants T,by omega,by rw [inverse h et,t]⟩

end Larger.Inverse

end OddSecants
