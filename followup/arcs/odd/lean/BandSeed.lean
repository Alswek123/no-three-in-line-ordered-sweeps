import BandShape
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
variable {d j k u v w n y h a b c e : ℕ}

theorem band_seed (hc : c ≤ 2) (h : Odd (Fintype.card F))
    (hu : c+n+e=u) (hq : 2*u+1 ≤ Fintype.card F) :
    ∃ (l : PG F) (R : Finset (PG F)), BandShape R l ∧ R.card=u ∧
      multiplicity R l=u ∧ (conic F ∩ R).card=c ∧
      (∑ x ∈ oddSecants (conic F),multiplicity R x)=c+2*e := by
  obtain ⟨l,t⟩ := secant_exists h
  obtain ⟨B,sb,off,g,z⟩ := pick_outside (a:=n) (b:=e) h t (by omega) (by omega)
  have h0 : l ∉ oddSecants (conic F) := by simp [oddSecants,t,Nat.odd_iff]
  rw [as_inter] at t
  obtain ⟨A,sa,r⟩ := exists_subset_card_eq (s:=conic F ∩ linePoints l) (hc.trans_eq t.symm)
  have i := sa.trans (inter_subset_left ..)
  have v := sa.trans (inter_subset_right ..)
  have dis : Disjoint A B := off.mono_left i
  have sz : (A ∪ B).card=u := by rw [card_union_of_disjoint dis];omega
  have m : conic F ∩ (A ∪ B)=A := by
    ext p
    rw [mem_inter,mem_union]
    constructor
    · rintro ⟨hp,w|w⟩
      · exact w
      exact (disjoint_left.mp off hp w).elim
    exact fun w => ⟨i w,Or.inl w⟩
  have col := union_subset v sb
  have clean : BandShape (A ∪ B) l := by
    refine ⟨fun _ hx => (off_axis col hx).trans (by decide),?_⟩
    intro x hx
    exact off_axis col (by intro q;subst x;exact h0 hx)
  refine ⟨l,_,clean,sz,(on_axis col).trans sz,by rw [m,r],?_⟩
  rw [flags_count,sum_union dis,z]
  have one : (∑ p ∈ A,(oddSecants (conic F) ∩ linePoints p).card)=c := by
    refine Eq.trans (sum_congr rfl (g:=fun _ => 1) ?_) (by simp [r])
    intro p hp
    exact tangent_one (odd_char h) (i hp)
  rw [one]

end Larger.Inverse

end OddSecants
