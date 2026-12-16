import BandCount
import StepAvoid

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
variable {d j k u v w n y h : ℕ}

/-- Away from its specified line, R has only multiplicities zero, one and two. -/
structure BandShape (R : Finset (PG F)) (l : PG F) : Prop where
  sparse : ∀ x, l ≠ x → multiplicity R x ≤ 2
  tangent : ∀ x ∈ oddSecants (conic F), multiplicity R x ≤ 1

theorem BandShape.total (s : BandShape R l) (u : ℕ) (t : multiplicity R l=u) :
    pairedTotal R+R.card+u^2=R.card^2+paired u+u := by
  have e (x : PG F) : paired (multiplicity R x)+multiplicity R x+
      (if l=x then u^2 else 0) =
      (multiplicity R x)^2+(if l=x then paired u+u else 0) := by
    by_cases a : l=x
    · subst x
      rw [t,if_pos rfl,if_pos rfl,add_comm (u^2)]
    rw [if_neg a,if_neg a,add_zero,add_zero]
    have b := s.sparse x a
    interval_cases multiplicity R x <;> decide
  have i := sum_congr (s₁:=univ) rfl (fun x _ => e x)
  simp only [sum_add_distrib,first_moment,second_moment,sum_ite_eq,mem_univ,if_true] at i
  unfold pairedTotal
  nlinarith

theorem BandShape.grow (ht : (2:F) ≠ 0) (s : BandShape R l)
    (hc : 2 ≤ multiplicity R l) (hb : R.card*(R.card+4) ≤ Fintype.card F) :
    ∃ p ∈ conic F,p ∉ R ∧ multiplicity (insert p R) l=multiplicity R l ∧
      BandShape (insert p R) l := by
  obtain ⟨p,hp,hn,ok⟩ := avoid ht R hb
  have w : ¬ Inc l p := by
    intro j
    have := (ok l j).1
    omega
  refine ⟨p,hp,hn,by simp [multiplicity,filter_insert,w],?_,?_⟩
  · intro x hx
    unfold multiplicity
    rw [filter_insert]
    split
    · rename_i h
      rw [card_insert_of_not_mem (by exact fun h' => hn (mem_filter.mp h').1)]
      exact Nat.succ_le_succ (ok x h).1
    exact s.sparse x hx
  intro x hx
  unfold multiplicity
  rw [filter_insert]
  split
  · rename_i h
    rw [card_insert_of_not_mem (by exact fun h' => hn (mem_filter.mp h').1)]
    exact Nat.succ_le_succ ((ok x h).2 hx).le
  exact s.tangent x hx

end Larger.Inverse

end OddSecants
