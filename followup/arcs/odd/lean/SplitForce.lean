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

omit [Field F] [Fintype F] in
theorem arc_remove {C : Finset (PG F)} (sub : A ⊆ C) :
    C \ A = C ∆ A := by
  ext p
  have m : p ∈ A → p ∈ C := fun h => sub h
  simp only [mem_symmDiff,mem_sdiff]
  tauto

theorem Hub.sign (H : Hub A B l) {u : PG F} (hx : u ∈ oddSecants B) (hn : l ≠ u) :
    u ∈ oddSecants (conic F) ↔ u ∈ oddSecants A := by
  have v : u ∉ oddSecants (conic F \ A) := by
    intro k
    have b : u ∈ ({l} : Finset (PG F)) := by rw [← H.common];exact mem_inter.mpr ⟨k,hx⟩
    exact hn (mem_singleton.mp b).symm
  rw [arc_remove H.sub,linear,mem_symmDiff] at v
  tauto

theorem Hub.cross (H : Hub A B l) {u : PG F} (hx : u ∈ oddSecants B) (hn : l ≠ u) :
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

theorem Hub.excludes (H : Hub A B l) (ht : (2:F) ≠ 0) : Disjoint A (linePoints l) := by
  have a := arc_conic ht l
  have b := mult_mono l H.sub
  rw [as_inter] at b
  have k := card_sdiff_add_card_inter A (linePoints l)
  rw [H.ac] at k
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (A \ linePoints l).card by omega)
  obtain ⟨pa,out⟩ := mem_sdiff.mp hp
  have w := lines_at H.col out
  have sub : linePoints p ∩ oddSecants B ⊆
      (linePoints p ∩ oddSecants (conic F)) ∪ heavy (A \ linePoints l) := by
    intro u hu
    obtain ⟨i,j⟩ := mem_inter.mp hu
    have ne : l ≠ u := by
      intro t
      subst u
      exact out (mem_line.mpr (inc_swap.mp (mem_line.mp i)))
    by_cases z : u ∈ oddSecants A
    · exact mem_union_left _ (mem_inter.mpr ⟨i,(H.sign j ne).mpr z⟩)
    have pos : 0 < multiplicity A u :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨pa,inc_swap.mp (mem_line.mp i)⟩⟩
    rw [oddSecants,mem_filter,and_iff_right (mem_univ _),Nat.odd_iff] at z
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [H.cross j ne]
    omega
  have e := (card_le_card sub).trans (card_union_le ..)
  rw [w,H.bc,inter_comm (linePoints p),tangent_one ht (H.sub pa)] at e
  have f := heavy_count (A \ linePoints l)
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
  by_contra! pos
  have lo : (A \ linePoints l).card=1 ∨ (A \ linePoints l).card=2 := by omega
  rcases lo with t|t <;> rw [t] at f <;> omega

end Larger.Inverse

end OddSecants
