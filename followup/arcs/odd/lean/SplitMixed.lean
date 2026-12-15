import SplitOnAxis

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

theorem mixed {a b j : ℕ} (hd : 2 ≤ j+a+b) (even : Even (j+a+b)) (hj : j ≤ 2)
    (h : Odd (Fintype.card F)) (ha : 2*a+1 ≤ Fintype.card F) (hb : 2*b+1 ≤ Fintype.card F) :
    ∃ S : Finset (PG F), S.card+2*j=Fintype.card F+1+(j+a+b) ∧
      (oddSecants S).card+2*(j+2*b)=Fintype.card F+1+(j+a+b)*Fintype.card F := by
  obtain ⟨l,t⟩ := secant_exists h
  obtain ⟨B,sb,off,g,c⟩ := pick_outside h t ha hb
  have n : l ∉ oddSecants (conic F) := by simp [oddSecants,t,Nat.odd_iff]
  rw [as_inter] at t
  obtain ⟨A,sa,k⟩ := exists_subset_card_eq (s:=conic F ∩ linePoints l) (hj.trans_eq t.symm)
  have u := sa.trans (inter_subset_left ..)
  have v := sa.trans (inter_subset_right ..)
  have dis : Disjoint A B := off.mono_left u
  have sz : (A ∪ B).card=j+a+b := by rw [card_union_of_disjoint dis];omega
  have m : conic F ∩ (A ∪ B)=A := by
    ext p
    rw [mem_inter,mem_union]
    constructor
    · rintro ⟨hp,w|w⟩
      · exact w
      exact (disjoint_left.mp off hp w).elim
    exact fun w => ⟨u w,Or.inl w⟩
  have ne : Even (A ∪ B).card := by rw [sz];exact even
  have col := union_subset v sb
  have o := aligned (A ∪ B) ne (by omega) col
  have f := (flag_lower (A ∪ B) (oddSecants (conic F))).2.mpr
    (fun p hp => off_axis col (show l ≠ p by intro q; exact n (q.symm ▸ hp)))
  rw [flags_count,sum_union dis,c] at f
  have one : (∑ p ∈ A,(oddSecants (conic F) ∩ linePoints p).card) = j := by
    refine Eq.trans (sum_congr rfl (g:=fun _ => 1) ?_) (by simp [k])
    intro p hp
    exact tangent_one (odd_char h) (u hp)
  rw [one] at f
  have x := delta_size (conic F) (A ∪ B)
  rw [m,k,conic_size,sz] at x
  have y := delta_size (oddSecants (conic F)) (oddSecants (A ∪ B))
  rw [← linear,odd_conic_card (odd_char h),o,sz,f] at y
  exact ⟨_,x,y⟩

theorem other_case (h : Odd (Fintype.card F)) (hq : 7 ≤ Fintype.card F) :
    ∃ S : Finset (PG F), S.card=7*Fintype.card F-9 ∧
      (oddSecants S).card=Fintype.card F+5 := by
  obtain ⟨T,k,o⟩ := mixed (a:=3) (b:=2) (j:=1) (by decide) (by decide) (by decide) h hq
    (by omega)
  norm_num at k o
  have et : Even T.card := by rw [Nat.even_iff];rw [Nat.odd_iff] at h;omega
  exact ⟨oddSecants T,by omega,by rw [inverse h et];omega⟩

end Larger.Inverse

end OddSecants
