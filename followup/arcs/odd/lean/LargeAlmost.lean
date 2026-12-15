import LargeZeros

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {S : Set (K × K)} {p q : Bi K}

def Almost (S : Set (K × K)) (p : Bi K) := {z | z ∈ S ∧ value z p ≠ 0}.Finite

theorem almost_of_all (h : ∀ z ∈ S,value z p = 0) : Almost S p :=
  Set.finite_empty.subset fun z hz => (hz.2 (h z hz.1)).elim

theorem least_almost [Infinite K] (hn : p ≠ 0) (hp : Almost S p) :
    ∃ B : Bi K, Squarefree B ∧ Almost S B ∧ ∀ Q, Almost S Q → B ∣ Q := by
  have hex : ∃ n, ∃ B : Bi K, B ≠ 0 ∧ Almost S B ∧ td B = n := ⟨td p,p,hn,hp,rfl⟩
  obtain ⟨B,hB,hA,e⟩ := Nat.find_spec hex
  have unit : ∀ f g : Bi K, B=f*g → Almost S f → IsUnit g := by
    intro f g h hf
    rw [h] at e hB
    have nf := left_ne_zero_of_mul hB
    have ng := right_ne_zero_of_mul hB
    have l := Nat.find_min' hex (m:=td f) ⟨f,nf,hf,rfl⟩
    rw [td_mul nf ng] at e
    exact unit_td ng (by omega)
  refine ⟨B,?_,hA,?_⟩
  · intro a hd
    obtain ⟨b,hb⟩ := hd
    refine unit (a*b) a (by rw [hb];ring) ?_
    apply Set.Finite.subset hA
    intro z hz
    refine ⟨hz.1,?_⟩
    have h := hz.2
    rw [map_mul,mul_ne_zero_iff] at h
    rw [hb,map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero h.1 h.1) h.2
  intro Q hQ
  by_cases eqn : Q = 0
  · rw [eqn]; exact dvd_zero _
  obtain ⟨a,b,c,hc,fa,fb⟩ := UniqueFactorizationMonoid.exists_reduced_factors B hB Q
  have na := right_ne_zero_of_mul (fa.symm ▸ hB : c*a ≠ 0)
  have nb := right_ne_zero_of_mul (fb.symm ▸ eqn : c*b ≠ 0)
  have u : IsUnit a := by
    refine unit c a fa.symm ?_
    apply Set.Finite.subset ((Set.Finite.union hA hQ).union (finite_common na nb hc))
    intro z hz
    by_cases h : value z B = 0
    · by_cases k : value z Q = 0
      · rw [← fa,map_mul] at h
        rw [← fb,map_mul] at k
        exact Or.inr ⟨(mul_eq_zero.mp h).resolve_left hz.2,(mul_eq_zero.mp k).resolve_left hz.2⟩
      exact Or.inl (Or.inr ⟨hz.1,k⟩)
    exact Or.inl (Or.inl ⟨hz.1,h⟩)
  rw [← fa,← fb]
  exact mul_dvd_mul (dvd_refl _) u.dvd

end Larger

end OddSecants
