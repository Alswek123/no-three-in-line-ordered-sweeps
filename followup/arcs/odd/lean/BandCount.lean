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
variable {d j k u v w n y h : ℕ}

/-- Twice the number of disjoint pairs contributed by a line of multiplicity m. -/
def paired (m : ℕ) : ℕ := 2*(m/2)

def pairedTotal (R : Finset (PG F)) := ∑ l,paired (multiplicity R l)

theorem paired_par (m : ℕ) : paired m + par m = m := by
  simp only [paired,par,Nat.odd_iff]
  split <;> omega

theorem paired_odd (R : Finset (PG F)) :
    pairedTotal R + (oddSecants R).card=R.card*(Fintype.card F+1) := by
  rw [pairedTotal,← omega_sum,← sum_add_distrib]
  simp_rw [paired_par]
  exact first_moment R

theorem paired_line_max {m : ℕ} (hm : m ≤ u) : m^2 ≤ m+u*paired m := by
  have g : m ≤ paired m+1 := by unfold paired;omega
  nlinarith [Nat.mul_le_mul_left m g,Nat.mul_le_mul_right (paired m) hm]

theorem paired_max (R : Finset (PG F)) (hm : ∀ y,multiplicity R y ≤ u) :
    R.card^2 ≤ R.card+u*pairedTotal R := by
  have e := sum_le_sum (s:=univ) (fun y _ => paired_line_max (hm y))
  rw [second_moment,sum_add_distrib,first_moment,← mul_sum] at e
  unfold pairedTotal
  nlinarith

theorem cross_flags (dis : Disjoint A B) :
    ∑ x,multiplicity A x*multiplicity B x = A.card*B.card := by
  rw [flags]
  simp only [univ_inter,pinned]
  refine Eq.trans (sum_congr rfl (g:=fun _ => B.card) ?_) (by simp)
  intro p hp
  rw [if_neg (disjoint_left.mp dis hp),add_zero]

theorem paired_defect (ht : (2:F) ≠ 0) (R : Finset (PG F))
    (e : (oddSecants (conic F ∆ R)).card+2*j=Fintype.card F+1+R.card*Fintype.card F) :
    pairedTotal R+2*(oddSecants (conic F) ∩ oddSecants R).card=R.card+2*j := by
  have t := paired_odd R
  have z := delta_size (oddSecants (conic F)) (oddSecants R)
  rw [← linear,odd_conic_card ht] at z
  nlinarith

end Larger.Inverse

end OddSecants
