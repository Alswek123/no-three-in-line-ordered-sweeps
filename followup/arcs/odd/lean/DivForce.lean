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


theorem Exchange.sign (H : Exchange n A B l) {u : PG F} (hx : u ∈ oddSecants B) (hn : l ≠ u) :
    u ∈ oddSecants (conic F) ↔ u ∈ oddSecants A := by
  have v : u ∉ oddSecants (conic F \ A) := by
    intro k
    have b : u ∈ ({l} : Finset (PG F)) := by rw [← H.common];exact mem_inter.mpr ⟨k,hx⟩
    exact hn (mem_singleton.mp b).symm
  rw [arc_remove H.sub,linear,mem_symmDiff] at v
  tauto

theorem Exchange.cross (H : Exchange n A B l) {u : PG F} (hx : u ∈ oddSecants B) (hn : l ≠ u) :
    multiplicity (A \ linePoints l) u = multiplicity A u := by
  have e : 0 < multiplicity B u := by
    rw [oddSecants,mem_filter,Nat.odd_iff] at hx
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (e : 0 < (B.filter (Inc u)).card)
  obtain ⟨py,iy⟩ := mem_filter.mp hy
  have g := lines_inter hn
  obtain ⟨p,ep⟩ := card_eq_one.mp g
  have v {x : PG F} (a : x ∈ linePoints l) (b : Inc u x) : x=p := by
    apply mem_singleton.mp
    rw [← ep]
    exact mem_inter.mpr ⟨a,mem_line.mpr b⟩
  rw [as_inter,as_inter]
  congr 1
  ext x
  rw [mem_inter,mem_sdiff,mem_inter]
  refine ⟨fun t => ⟨t.1.1,t.2⟩,?_⟩
  rintro ⟨a,b⟩
  refine ⟨⟨a,?_⟩,b⟩
  intro c
  have eq := (v c (mem_line.mp b)).trans (v (H.col py) iy).symm
  exact disjoint_left.mp H.off (H.sub a) (eq.symm ▸ py)

theorem Exchange.excludes (H : Exchange n A B l) (ht : (2:F) ≠ 0) (hn : 3 ≤ n) :
    Disjoint A (linePoints l) := by
  have a := arc_conic ht l
  have b := mult_mono l H.sub
  rw [as_inter] at b
  have k := card_sdiff_add_card_inter A (linePoints l)
  rw [H.ac] at k
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (A \ linePoints l).card by omega)
  obtain ⟨pa,out⟩ := mem_sdiff.mp hp
  have w := lines_at H.col out
  have price (u : PG F) (i : u ∈ linePoints p) :
      1+(if u ∈ oddSecants B then 1 else 0) ≤
      multiplicity (A \ linePoints l) u+(if u ∈ oddSecants (conic F) then 1 else 0) := by
    have ne : l ≠ u := by
      intro t
      subst u
      exact out (mem_line.mpr (inc_swap.mp (mem_line.mp i)))
    have pos : 0 < multiplicity (A \ linePoints l) u :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_sdiff.mpr ⟨pa,out⟩,inc_swap.mp (mem_line.mp i)⟩⟩
    by_cases j : u ∈ oddSecants B
    · rw [if_pos j]
      by_cases t : u ∈ oddSecants (conic F)
      · rw [if_pos t]
        omega
      have d := mt (H.sign j ne).mpr t
      rw [oddSecants,mem_filter,and_iff_right (mem_univ _),Nat.odd_iff] at d
      rw [← H.cross j ne] at d
      omega
    rw [if_neg j]
    omega
  have g := sum_le_sum price
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,
    line_card,pinned,if_pos (mem_sdiff.mpr ⟨pa,out⟩),w,H.bc,Nat.cast_id] at g
  rw [inter_comm (linePoints p),tangent_one ht (H.sub pa)] at g
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
  omega

end Larger.Inverse

end OddSecants
