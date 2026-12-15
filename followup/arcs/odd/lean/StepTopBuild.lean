import StepRoof
import StepInternal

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

theorem aligned (R : Finset (PG F)) (he : Even R.card) (h : 2 ≤ R.card)
    (sub : R ⊆ linePoints l) : (oddSecants R).card=R.card*Fintype.card F := by
  apply (pencil_bound R he h).2.mpr
  intro x
  rw [as_inter]
  by_cases e : l=x
  · subst x
    rw [inter_eq_left.mpr sub]
    omega
  exact Or.inl ((card_le_card (inter_subset_inter sub (Subset.refl _))).trans_eq (lines_inter e))

theorem top_build {d j : ℕ} (hd : 2 ≤ d) (even : Even d) (hj : j ≤ 2)
    (h : Odd (Fintype.card F)) (hq : 2*d+1 ≤ Fintype.card F) :
    ∃ S : Finset (PG F), S.card+2*j=Fintype.card F+1+d ∧
      (oddSecants S).card+2*j=Fintype.card F+1+d*Fintype.card F := by
  obtain ⟨l,t⟩ := secant_exists h
  have e := inside_count h t
  rw [as_inter] at t
  obtain ⟨A,sa,k⟩ := exists_subset_card_eq (s:=conic F ∩ linePoints l) (hj.trans_eq t.symm)
  obtain ⟨B,sb,g⟩ := exists_subset_card_eq (s:=inside l) (show d-j ≤ (inside l).card by omega)
  have u := sa.trans (inter_subset_left ..)
  have v := sa.trans (inter_subset_right ..)
  have b : B ⊆ linePoints l := sb.trans (filter_subset _ _)
  have off : Disjoint (conic F) B := disjoint_left.mpr fun _ hp hp' =>
    inside_off (odd_char h) (sb hp') hp
  have dis : Disjoint A B := off.mono_left u
  have sz : (A ∪ B).card=d := by rw [card_union_of_disjoint dis];omega
  have m : conic F ∩ (A ∪ B)=A := by
    ext p
    rw [mem_inter,mem_union]
    constructor
    · rintro ⟨hp,w|w⟩
      · exact w
      exact (disjoint_left.mp off hp w).elim
    exact fun a => ⟨u a,Or.inl a⟩
  have ne : Even (A ∪ B).card := by rw [sz];exact even
  have o := aligned (A ∪ B) ne (by omega) (union_subset v b)
  have r := roof h (A ∪ B) ne
  rw [m,k,sz] at r
  have f := (flag_lower (A ∪ B) (oddSecants (conic F))).1
  rw [flags_count,sum_union dis] at f
  have one : (∑ p ∈ A,(oddSecants (conic F) ∩ linePoints p).card) = j := by
    refine Eq.trans (sum_congr rfl (g:=fun _ => 1) ?_) (by simp [k])
    intro p hp
    exact tangent_one (odd_char h) (u hp)
  have zero : (∑ p ∈ B,(oddSecants (conic F) ∩ linePoints p).card) = 0 := by
    apply sum_eq_zero
    intro p hp
    rw [← as_inter]
    exact (mem_filter.mp (sb hp)).2
  rw [one,zero] at f
  have x := delta_size (conic F) (A ∪ B)
  rw [m,k,conic_size,sz] at x
  have y := delta_size (oddSecants (conic F)) (oddSecants (A ∪ B))
  rw [← linear,odd_conic_card (odd_char h),o,sz] at y
  exact ⟨_,x,by omega⟩

end Larger.Inverse

end OddSecants
