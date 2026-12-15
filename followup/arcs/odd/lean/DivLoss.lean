import DivAligned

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

structure Exchange (n : ℕ) (A B : Finset (PG F)) (l : PG F) : Prop where
  sub : A ⊆ conic F
  ac : A.card=n
  off : Disjoint (conic F) B
  bc : B.card=n
  col : B ⊆ linePoints l
  common : oddSecants (conic F \ A) ∩ oddSecants B = {l}

theorem exchange_line (h : Odd (Fintype.card F)) (hn : 3 ≤ n) (od : Odd n)
    (sub : A ⊆ conic F) (ac : A.card=n) (off : Disjoint (conic F) B) (bc : B.card=n)
    (low : (oddSecants ((conic F \ A) ∆ B)).card+n^2=(2*n+1)*Fintype.card F) :
    ∃ l, Exchange n A B l := by
  have oa : Odd A.card := by rw [ac];exact od
  have ob : Odd B.card := by rw [bc];exact od
  have z := outside_odd h sub oa off ob
  rw [Nat.odd_iff] at z
  have s := delta_size (oddSecants (conic F \ A)) (oddSecants B)
  rw [← linear] at s
  have g := arc_deletion (odd_char h) A
  rw [inter_eq_right.mpr sub,ac] at g
  have i := easy_pencil B
  rw [bc] at i
  have y : 1 ≤ (oddSecants (conic F \ A) ∩ oddSecants B).card := by omega
  have o : (oddSecants B).card=B.card*Fintype.card F+1 := by
    rw [bc]
    nlinarith only [y,g,s,low,i]
  obtain ⟨l,col⟩ := axis_forced (by omega) o
  obtain ⟨u,e⟩ := card_eq_one.mp
    (show (oddSecants (conic F \ A) ∩ oddSecants B).card=1 by
      rw [bc] at o
      nlinarith only [g,s,low,o])
  have i : Odd (conic F \ A).card := by
    have w := card_sdiff_add_card_eq_card sub
    rw [conic_size] at w
    rw [Nat.odd_iff] at h oa ⊢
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
    have y := pencil_in col ob hp t
    have r : x ∈ ({u}:Finset (PG F)) := by rw [← e];exact mem_inter.mpr ⟨z,y⟩
    rw [← mem_singleton.mp r,mem_line,inc_swap]
    exact mem_line.mp t
  exact ⟨u,sub,ac,off,bc,v,e⟩

theorem exchange_of_level (h : Odd (Fintype.card F)) (hn : 3 ≤ n) (od : Odd n)
     (R : Finset (PG F)) (rc : R.card=2*n)
    (ac : (conic F ∩ R).card=n) (w : (oddSecants (conic F ∆ R)).card+n^2=(2*n+1)*Fintype.card F) :
    ∃ A B : Finset (PG F), ∃ l, Exchange n A B l := by
  refine ⟨conic F ∩ R,R \ conic F,exchange_line h hn od (inter_subset_left ..) ac ?_ ?_ ?_⟩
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
