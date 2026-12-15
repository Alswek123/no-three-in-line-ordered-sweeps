import SplitLine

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

structure Hub (A B : Finset (PG F)) (l : PG F) : Prop where
  sub : A ⊆ conic F
  ac : A.card=3
  off : Disjoint (conic F) B
  bc : B.card=3
  col : B ⊆ linePoints l
  common : oddSecants (conic F \ A) ∩ oddSecants B = {l}

theorem hub_line (h : Odd (Fintype.card F)) (sub : A ⊆ conic F) (ac : A.card=3)
    (off : Disjoint (conic F) B) (bc : B.card=3)
    (low : (oddSecants ((conic F \ A) ∆ B)).card+9=7*Fintype.card F) :
    ∃ l, Hub A B l := by
  have s := delta_size (oddSecants (conic F \ A)) (oddSecants B)
  rw [← linear] at s
  have g := arc_deletion (odd_char h) A
  rw [inter_eq_right.mpr sub,ac] at g
  have onl : ∃ l,B ⊆ linePoints l := by
    rcases three_disjunction B bc with a|e
    · have t := (arc_eq B).mpr a
      rw [bc] at t
      norm_num at t g
      omega
    exact e
  obtain ⟨l,col⟩ := onl
  have o := axis_three bc col
  obtain ⟨u,e⟩ := card_eq_one.mp
    (show (oddSecants (conic F \ A) ∩ oddSecants B).card=1 by norm_num at g;omega)
  have i : Odd (conic F \ A).card := by
    rw [Nat.odd_iff,card_sdiff sub,conic_size,ac]
    rw [Nat.odd_iff] at h
    omega
  have v : B ⊆ linePoints u := by
    intro p hp
    have w := parity (conic F \ A) (linePoints p)
    have no : p ∉ conic F \ A := fun hx => disjoint_left.mp off (mem_sdiff.mp hx).1 hp
    rw [pinned,if_neg no,add_zero] at w
    rw [Nat.odd_iff] at i
    obtain ⟨x,hx⟩ := card_pos.mp
      (show 0 < (linePoints p ∩ oddSecants (conic F \ A)).card by omega)
    obtain ⟨t,z⟩ := mem_inter.mp hx
    have y := pencil_in col (by rw [bc];decide) hp t
    have r : x ∈ ({u}:Finset (PG F)) := by rw [← e];exact mem_inter.mpr ⟨z,y⟩
    rw [← mem_singleton.mp r,mem_line,inc_swap]
    exact mem_line.mp t
  exact ⟨u,sub,ac,off,bc,v,e⟩

theorem hub_of_six (h : Odd (Fintype.card F)) (R : Finset (PG F)) (rc : R.card=6)
    (ac : (conic F ∩ R).card=3) (w : (oddSecants (conic F ∆ R)).card+9=7*Fintype.card F) :
    ∃ A B : Finset (PG F), ∃ l, Hub A B l := by
  refine ⟨conic F ∩ R,R \ conic F,hub_line h (inter_subset_left ..) ac ?_ ?_ ?_⟩
  · exact disjoint_left.mpr fun _ hp hx => (mem_sdiff.mp hx).2 hp
  · have e := card_sdiff_add_card_inter R (conic F)
    rw [inter_comm R] at e
    omega
  have i : (conic F \ (conic F ∩ R)) ∆ (R \ conic F)=conic F ∆ R := by
    ext
    simp only [mem_symmDiff,mem_sdiff,mem_inter]
    tauto
  rwa [i]

end Larger.Inverse

end OddSecants
