import LargeAtContact

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p : Bi K} {w : K × K} {x : K}

def relation (a b c d m t : K) :=
  d^2*m^2 - 2*d*b*m*t + (b^2-4*a*c)*t^2 - 4*a*d*t

theorem rel_zero {m t a b c d x y : K} {f : K[X]} (h : (X-C y)^2 ∣ f)
    (he : f = C a*(X-C x)^2 + (C m*(X-C x)+C t) *
       (C b*(X-C x)+C d + C c*(C m*(X-C x)+C t))) :
    relation a b c d m t = 0 := by
  have h0 : f.eval y = 0 :=
    dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide : 2≠0)).trans h)
  have h1 := deriv_double h
  have e : relation a b c d m t =
      ((derivative f).eval y)^2-4*(a+b*m+c*m^2)*f.eval y := by
    rw [he]
    simp [relation,derivative_mul,derivative_X_sub_C_sq]
    ring
  rw [e,h0,h1]
  ring

theorem dual_relation (h : td p = 2) (ht : Touch p w x) :
    ∃ a b c d : K, a ≠ 0 ∧ d ≠ 0 ∧
      ∀ r : K × K, ∀ y, Touch p r y →
      relation a b c d (r.1-w.1) ((r.1-w.1)*x+(r.2-w.2)) = 0 := by
  obtain ⟨a,b,c,d,na,nd,hf⟩ := contact_form h ht
  refine ⟨a,b,c,d,na,nd,?_⟩
  intro r y hy
  have e : lineAt r-lineAt w = C (r.1-w.1)*(X-C x)+C ((r.1-w.1)*x+(r.2-w.2)) := by
    simp only [lineAt,map_add,map_sub,map_mul]
    ring
  apply rel_zero (x:=x) hy.two
  rw [hf,e]

end Larger

end OddSecants
