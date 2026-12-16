import FlankFlags
import FlankLine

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

theorem ray_size (ht : (2:F) ≠ 0) (sa : A ⊆ conic F) :
    2*(rays A).card=A.card^2+A.card := by
  have g (x : PG F) :
      2*(if x ∈ rays A then 1 else 0)+multiplicity A x=
      multiplicity A x^2+2*(if x ∈ oddSecants (conic F) then multiplicity A x else 0) := by
    have t := mult_mono x sa
    by_cases e : x ∈ oddSecants (conic F)
    · have i := tangent_mult ht e
      have b : multiplicity A x ≤ 1 := by omega
      simp only [mem_rays,e,if_true,true_and]
      interval_cases multiplicity A x <;> decide
    have b := t.trans (arc_conic ht x)
    simp only [mem_rays,e,if_false,false_and,or_false]
    interval_cases multiplicity A x <;> decide
  have e := sum_congr (s₁:=univ) rfl (fun x _ => g x)
  have z : (∑ x,if x ∈ rays A then 1 else 0)=(rays A).card := by simp
  simp only [sum_add_distrib,← mul_sum,z,over_lines,tangent_selected ht sa,
    first_moment,second_moment] at e
  nlinarith

theorem project_regular (ht : (2:F) ≠ 0) (sa : A ⊆ conic F)
    (hx : x ∈ rays A) (hp : p ∈ conic F) (he : p ∉ A) : p ∉ linePoints x := by
  intro hw
  have g : insert p A ⊆ conic F := insert_subset hp sa
  have r := mult_mono x g
  rw [multiplicity,filter_insert,if_pos (mem_line.mp hw),card_insert_of_not_mem
    (show p ∉ A.filter (Inc x) from fun h => he (mem_filter.mp h).1)] at r
  change multiplicity A x+1 ≤ multiplicity (conic F) x at r
  rcases mem_rays.mp hx with a|⟨b,a⟩
  · have t := arc_conic ht x
    omega
  have t := tangent_mult ht b
  omega

end Larger.Inverse

end OddSecants
