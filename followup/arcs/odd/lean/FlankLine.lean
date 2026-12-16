import BandCarrier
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

/-- Chords and tangents of the selected part of a conic, with repetitions suppressed. -/
def rays (A : Finset (PG F)) : Finset (PG F) :=
  univ.filter fun x => multiplicity A x=2 ∨
    (x ∈ oddSecants (conic F) ∧ multiplicity A x=1)

def missed (A B : Finset (PG F)) := (rays A).filter (fun x => multiplicity B x=0)

theorem mem_rays : x ∈ rays A ↔ multiplicity A x=2 ∨
    (x ∈ oddSecants (conic F) ∧ multiplicity A x=1) := by
  rw [rays,mem_filter,and_iff_right (mem_univ _)]

theorem tangent_mult (ht : (2:F) ≠ 0) (hx : x ∈ oddSecants (conic F)) :
    multiplicity (conic F) x=1 := by
  have t := arc_conic ht x
  have i := (mem_filter.mp hx).2
  rw [Nat.odd_iff] at i
  omega

theorem off_cost (ht : (2:F) ≠ 0) (sa : A ⊆ conic F) (sub : B ⊆ linePoints l)
    (sec : multiplicity (conic F) l=2) (off : multiplicity A l=0)
    (dis : Disjoint A B) (x : PG F) :
    paired (multiplicity (A ∪ B) x)+
        2*(if x ∈ oddSecants (conic F) then par (multiplicity (A ∪ B) x) else 0)+
        (multiplicity A x)^2+2*(if x ∈ oddSecants (conic F) then multiplicity A x else 0)
      = 2*(multiplicity A x*multiplicity B x)+multiplicity A x+
        2*(if x ∈ oddSecants (conic F) then multiplicity B x else 0)+
        4*(if x ∈ missed A B then 1 else 0)+(if l=x then paired B.card else 0) := by
  simp only [multi_union dis,missed,mem_filter,mem_rays]
  by_cases ne : l=x
  · subst x
    have g : l ∉ oddSecants (conic F) := by simp [oddSecants,sec,Nat.odd_iff]
    simp [off,on_axis sub,g]
  rw [if_neg ne]
  have z := off_axis sub ne
  have g := mult_mono x sa
  by_cases e : x ∈ oddSecants (conic F)
  · have u := tangent_mult ht e
    have a : multiplicity A x ≤ 1 := by omega
    simp only [e,if_true,true_and]
    interval_cases multiplicity A x <;> interval_cases multiplicity B x <;> decide
  have u := arc_conic ht x
  have a : multiplicity A x ≤ 2 := by omega
  simp only [e,if_false,false_and,or_false]
  interval_cases multiplicity A x <;> interval_cases multiplicity B x <;> decide

end Larger.Inverse

end OddSecants
