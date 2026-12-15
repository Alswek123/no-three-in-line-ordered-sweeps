import SplitForce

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

def centre (U : Finset F) (m : F) := m/2 ∈ U ∧ ∀ x ∈ U,m-x ∈ U

theorem sign_iff (ht : (2:F) ≠ 0) (U : Finset F) (m : F) :
    (∀ b : F, affine (some m,b) ∈ oddSecants (conic F) ↔
      affine (some m,b) ∈ oddSecants (U.image parab)) ↔ centre U m := by
  have e (b : F) : multiplicity (U.image parab) (affine (some m,b)) =
      (U.filter (fun x => x^2-m*x=b)).card := by
    rw [multiplicity,card_filter,sum_image parab_inj.injOn,card_filter]
    simp [parab,intercept]
  have d (b : F) : multiplicity (conic F) (affine (some m,b)) = (rootsAt m b).card := by
    simp [conic_mult,parab,intercept,rootsAt]
  simp only [oddSecants,mem_filter,mem_univ,true_and,d,e,roots_parity ht]
  have pair {x b : F} (hx : x^2-m*x=b) {y : F} :
      y^2-m*y=b ↔ y=x ∨ y=m-x := by
    constructor
    · intro hy
      have t : (y-x)*(y-(m-x))=0 := by linear_combination hy-hx
      simpa only [sub_eq_zero] using mul_eq_zero.mp t
    rintro (rfl|rfl)
    · exact hx
    linear_combination hx
  have t : Odd (U.filter (fun x => x^2-m*x=tangentAt m)).card ↔ m/2 ∈ U := by
    by_cases e : m/2 ∈ U
    · have i : U.filter (fun x => x^2-m*x=tangentAt m)={m/2} := by
        ext y
        rw [mem_filter,tangent_root ht,mem_singleton]
        exact ⟨And.right,fun h => ⟨h.symm ▸ e,h⟩⟩
      rw [i,card_singleton]
      exact iff_of_true (by decide) e
    have i : U.filter (fun x => x^2-m*x=tangentAt m)=∅ := by
      ext y
      rw [mem_filter,tangent_root ht]
      rw [iff_false_intro (not_mem_empty y),iff_false]
      rintro ⟨hy,f⟩
      exact e (f ▸ hy)
    rw [i,card_empty]
    exact iff_of_false (by decide) e
  constructor
  · intro g
    constructor
    · exact t.mp ((g (tangentAt m)).mp rfl)
    intro x hx
    apply Classical.byContradiction
    intro n
    have bad : x ≠ m/2 := by
      intro z
      apply n
      rw [show m-x=x by rw [eq_div_iff ht] at z;linear_combination -z]
      exact hx
    have k : U.filter (fun y => y^2-m*y=x^2-m*x)={x} := by
      ext y
      rw [mem_filter,pair (x:=x) rfl,mem_singleton]
      exact ⟨fun o => o.2.resolve_right (fun t => n (t ▸ o.1)),fun t => ⟨t.symm ▸ hx,Or.inl t⟩⟩
    apply bad
    rw [← tangent_root ht]
    exact (g _).mpr (by rw [k,card_singleton];decide)
  rintro ⟨u,f⟩ b
  by_cases h : b=tangentAt m
  · subst b
    exact iff_of_true rfl (t.mpr u)
  rw [iff_false_intro h,false_iff]
  by_cases non : (U.filter (fun y => y^2-m*y=b)).Nonempty
  · obtain ⟨x,t⟩ := non
    obtain ⟨hx,v⟩ := mem_filter.mp t
    have ne : x ≠ m-x := by
      intro z
      apply h
      rw [← v,tangent_root ht,eq_div_iff ht]
      linear_combination z
    have k : U.filter (fun y => y^2-m*y=b)={x,m-x} := by
      ext y
      rw [mem_filter,pair v,mem_insert,mem_singleton]
      refine ⟨fun o => o.2,fun o => ⟨?_,o⟩⟩
      rcases o with rfl|rfl
      · exact hx
      exact f x hx
    rw [k,card_pair ne]
    decide
  rw [not_nonempty_iff_eq_empty.mp non,card_empty]
  simp

end Larger.Inverse

end OddSecants
