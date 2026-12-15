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

theorem sec_ext (h : Odd (Fintype.card F)) (hl : multiplicity (conic F) l=2) :
    (exterior F ∩ linePoints l).card=(inside l).card := by
  have e : exterior F ∩ linePoints l =
      (linePoints l).filter (fun p => multiplicity (oddSecants (conic F)) p=2) := by
    ext p
    simp [exterior,and_comm]
  have n : l ∉ oddSecants (conic F) := by simp [oddSecants,hl,Nat.odd_iff]
  have z : (∑ p ∈ linePoints l, multiplicity (oddSecants (conic F)) p)+(inside l).card=
      (linePoints l).card+(exterior F ∩ linePoints l).card := by
    have i : (linePoints l).card=∑ _ ∈ linePoints l,(1:ℕ) := by simp
    rw [e,inside,card_filter,card_filter,i,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    have k : multiplicity (oddSecants (conic F)) p ≤ 2 := by
      rw [as_inter]
      exact conic_sparse (odd_char h) p
    split_ifs <;> omega
  rw [pinned,if_neg n,odd_conic_card (odd_char h),line_card] at z
  omega

theorem pick_outside {a b : ℕ} (h : Odd (Fintype.card F)) (hl : multiplicity (conic F) l=2)
    (ha : 2*a+1 ≤ Fintype.card F) (hb : 2*b+1 ≤ Fintype.card F) :
    ∃ B : Finset (PG F), B ⊆ linePoints l ∧ Disjoint (conic F) B ∧ B.card=a+b ∧
      (∑ p ∈ B, (oddSecants (conic F) ∩ linePoints p).card)=2*b := by
  have e := inside_count h hl
  have w := sec_ext h hl
  obtain ⟨I,si,ic⟩ := exists_subset_card_eq (s:=inside l) (show a ≤ (inside l).card by omega)
  obtain ⟨E,se,ec⟩ := exists_subset_card_eq (s:=exterior F ∩ linePoints l)
    (show b ≤ (exterior F ∩ linePoints l).card by omega)
  have p0 (p : PG F) (hp : p ∈ I) : (oddSecants (conic F) ∩ linePoints p).card=0 := by
    rw [← as_inter]
    exact (mem_filter.mp (si hp)).2
  have p2 (p : PG F) (hp : p ∈ E) : (oddSecants (conic F) ∩ linePoints p).card=2 :=
    ext_mem.mp (mem_inter.mp (se hp)).1
  have dis : Disjoint I E := disjoint_left.mpr fun p hp hq => by
    have := p0 p hp
    have := p2 p hq
    omega
  refine ⟨I ∪ E,union_subset (si.trans (filter_subset _ _)) (se.trans (inter_subset_right ..)),?_,
    by rw [card_union_of_disjoint dis,ic,ec],?_⟩
  · apply disjoint_left.mpr
    intro p hp hx
    have k := tangent_one (odd_char h) hp
    rcases mem_union.mp hx with hx|hx
    · have := p0 p hx
      omega
    have := p2 p hx
    omega
  rw [sum_union dis,sum_congr (s₁:=I) rfl p0,sum_congr (s₁:=E) rfl p2]
  simp [ec,mul_comm]

end Larger.Inverse

end OddSecants
