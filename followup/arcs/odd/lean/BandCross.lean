import BandCount
import TripleModels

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

theorem paired_small {a b : ℕ} (s : a ≤ 1) :
    a*b ≤ paired (a+b) ∧ 2*(a*b)+b ≤ paired (a+b)+b^2 := by
  have h : a=0 ∨ a=1 := by omega
  rcases h with rfl|rfl
  · simp only [zero_mul,zero_add]
    exact ⟨Nat.zero_le _,by nlinarith⟩
  rw [one_mul]
  have g : b ≤ paired (1+b) := by unfold paired;omega
  refine ⟨g,?_⟩
  by_cases t : b=1
  · subst b
    decide
  rcases (show b=0 ∨ 2 ≤ b by omega) with e|e
  · subst b
    decide
  nlinarith

theorem paired_cross (sub : A ⊆ linePoints l) (off : multiplicity B l=0)
    (dis : Disjoint A B) :
    A.card*B.card+paired A.card ≤ pairedTotal (A ∪ B) ∧
    2*(A.card*B.card)+B.card+paired A.card ≤ pairedTotal (A ∪ B)+B.card^2 := by
  have g (x : PG F) :
      multiplicity A x*multiplicity B x+(if l=x then paired A.card else 0) ≤
        paired (multiplicity (A ∪ B) x) ∧
      2*(multiplicity A x*multiplicity B x)+multiplicity B x+
        (if l=x then paired A.card else 0) ≤
        paired (multiplicity (A ∪ B) x)+(multiplicity B x)^2 := by
    rw [multi_union dis]
    by_cases e : l=x
    · subst x
      simp [off,on_axis sub]
    simpa [e] using paired_small (b:=multiplicity B x) (off_axis sub e)
  have p := sum_le_sum (s:=univ) (fun x _ => (g x).1)
  have q := sum_le_sum (s:=univ) (fun x _ => (g x).2)
  simp only [sum_add_distrib,← mul_sum,cross_flags dis,first_moment,second_moment,sum_ite_eq,
    mem_univ,if_true] at p q
  exact ⟨p,by unfold pairedTotal;nlinarith⟩

theorem paired_split (R : Finset (PG F)) (l : PG F) :
    ∃ v, multiplicity R l+v=R.card ∧
      multiplicity R l*v+paired (multiplicity R l) ≤ pairedTotal R ∧
      2*(multiplicity R l*v)+v+paired (multiplicity R l) ≤ pairedTotal R+v^2 := by
  let A := R ∩ linePoints l
  let B := R \ linePoints l
  have dis : Disjoint A B :=
    disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hq).2 (mem_inter.mp hp).2
  have e : A ∪ B=R := by ext;simp [A,B];tauto
  have o : multiplicity B l=0 := by
    rw [as_inter,card_eq_zero]
    ext x
    simp [B]
  have t := paired_cross (show A ⊆ linePoints l from inter_subset_right ..) o dis
  rw [e] at t
  rw [as_inter]
  exact ⟨B.card,(card_union_of_disjoint dis).symm.trans (congrArg card e),t⟩

end Larger.Inverse

end OddSecants
