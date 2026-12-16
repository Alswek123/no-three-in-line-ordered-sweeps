import CyclicCross

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Cross

variable {F K : Type*} [Field F] [Field K] [Fintype F] [Fintype K]
variable {f : F × K → F × K} {i j : F}

omit [Fintype K] in
theorem shift {A B C D E G : K} (ht : (2:K) ≠ 0)
    (h : ∀ x, A*x^2+B*x+C ≠ D*x^2+E*x+G) :
    ∃ t, 2*A*t+B = 2*D*t+E := by
  by_cases ad : A = D
  · subst D
    have he : B = E := by
      by_contra k
      let x := (G-C)/(B-E)
      have hz : x*(B-E) = G-C := div_mul_cancel₀ _ (sub_ne_zero.mpr k)
      apply h x
      linear_combination hz
    exact ⟨0,by rw [he]⟩
  let t := (E-B)/(2*(A-D))
  have hz : t*(2*(A-D)) = E-B := div_mul_cancel₀ _ (mul_ne_zero ht (sub_ne_zero.mpr ad))
  exact ⟨t,by linear_combination hz⟩

theorem standard (h : Separated (west f) (east f)) (ij : i ≠ j)
    (odd : Odd (Fintype.card K)) (size : Fintype.card F+1 < Fintype.card K) :
    ∃ (r : Chart K) (a c : K), r.A ≠ 0 ∧ a ≠ 0 ∧ Represents f r i sq ∧
      Represents f r j (par a c) ∧ apart sq (par a c) := by
  obtain ⟨A,B,C,ha,u⟩ := (h.free_row i).quadratic odd
  obtain ⟨D,E,G,hd,v⟩ := (h.free_row j).quadratic odd
  have inj := h.east_inj odd size
  have dis (x : K) : A*x^2+B*x+C ≠ D*x^2+E*x+G := by
    intro e
    apply ij
    have ee : east f (i,x) = east f (j,x) := Prod.ext rfl ((u x).trans (e.trans (v x).symm))
    exact congrArg Prod.fst (inj ee)
  obtain ⟨t,e⟩ := shift (odd_char odd) dis
  let r : Chart K := ⟨t,A,2*A*t+B,A*t^2+B*t+C⟩
  let a := D/A
  let c := (D*t^2+E*t+G-r.C)/A
  have g : Represents f r i sq := by
    intro x
    simp only [r,u,sq]
    ring
  have k : Represents f r j (par a c) := by
    have p : A*a=D := mul_div_cancel₀ D ha
    have q : A*c=D*t^2+E*t+G-r.C := mul_div_cancel₀ _ ha
    intro x
    rw [v]
    change D*(x+t)^2+E*(x+t)+G = A*(a*x^2+c)+(2*A*t+B)*x+r.C
    rw [e]
    linear_combination -x^2*p - q
  exact ⟨r,a,c,ha,div_ne_zero hd ha,g,k,distinct inj ij g k⟩

omit [Fintype F] in
theorem extra (h : Separated (west f) (east f))
    (odd : Odd (Fintype.card K)) (i : F) {r : Chart K} (hr : r.A ≠ 0) :
    ∃ (a b c : K), a ≠ 0 ∧ Represents f r i (quad a b c) := by
  obtain ⟨A,B,C,ha,u⟩ := (h.free_row i).quadratic odd
  let a := A/r.A
  let b := (2*A*r.t+B-r.B)/r.A
  let c := (A*r.t^2+B*r.t+C-r.C)/r.A
  have p : r.A*a=A := mul_div_cancel₀ _ hr
  have q : r.A*b=2*A*r.t+B-r.B := mul_div_cancel₀ _ hr
  have s : r.A*c=A*r.t^2+B*r.t+C-r.C := mul_div_cancel₀ _ hr
  refine ⟨a,b,c,div_ne_zero ha hr,?_⟩
  intro x
  rw [u,quad]
  linear_combination -x^2*p - x*q - s

end Cross

end CyclicTriples
