import LargeProjectivity

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {F : Type*} [Field F]

def ux (a b x y : F) := a*x+b*y

theorem axes {D E : F} (nz : D ≠ 0 ∨ E ≠ 0) : ∃ d e : F, d*E-e*D ≠ 0 := by
  rcases nz with h|h
  · exact ⟨0,1,by simpa using h⟩
  exact ⟨1,0,by simpa using h⟩

theorem quad_axes (A B C D E d e : F) :
    ∃ a b c : F, ∀ x y : F, (d*E-e*D)^2 * quad A B C D E x y =
      a*(ux d e x y)^2+ux D E x y * (b*ux d e x y+c*ux D E x y+(d*E-e*D)^2) := by
  refine ⟨A*E^2-B*E*D+C*D^2, -2*A*E*e+B*(E*d+e*D)-2*C*d*D,
    A*e^2-B*d*e+C*d^2,?_⟩
  intro x y
  unfold ux quad
  ring

theorem same_axes {d e D E x y u v : F} (h : d*E-e*D ≠ 0)
    (hx : ux d e x y = ux d e u v) (hy : ux D E x y = ux D E u v) :
    x=u ∧ y=v := by
  unfold ux at hx hy
  constructor
  · apply mul_left_cancel₀ h
    linear_combination E*hx-e*hy
  apply mul_left_cancel₀ h
  linear_combination d*hy-D*hx

variable {ι : Type*} [Fintype ι]

theorem linear_few {v : ι → F × F} {n : ℕ} (h : ∀ l, (affThrough v l).card ≤ n)
    (w : F × F) (D E K : F) (ne : D ≠ 0 ∨ E ≠ 0 ∨ K ≠ 0) :
    #{i | ux D E ((v i).1-w.1) ((v i).2-w.2) + K = 0} ≤ n := by
  by_cases nz : E ≠ 0
  · apply le_trans _ (h (some (-D/E),(D*w.1+E*w.2-K)/E))
    apply card_le_card
    intro i hi
    have t := (mem_filter.mp hi).2
    unfold ux at t
    refine mem_filter.mpr ⟨mem_univ i,?_⟩
    simp only [intercept]
    field_simp
    linear_combination t
  rw [not_ne_iff.mp nz]
  by_cases nd : D ≠ 0
  · apply le_trans _ (h (none,(D*w.1-K)/D))
    apply card_le_card
    intro i hi
    have t := (mem_filter.mp hi).2
    unfold ux at t
    refine mem_filter.mpr ⟨mem_univ i,?_⟩
    simp only [intercept]
    field_simp
    linear_combination t
  have nk := (ne.resolve_left nd).resolve_left nz
  simp [not_ne_iff.mp nd,ux,nk]

theorem first_nonzero {v : ι → F × F} {n : ℕ} (h : ∀ l, (affThrough v l).card ≤ n)
    {S : Finset ι} (hs : 2*n < S.card) {w : F × F} {D E d e a b c z : F}
    (nz : D ≠ 0 ∨ E ≠ 0) (zn : z ≠ 0)
    (he : ∀ i ∈ S, let x := (v i).1-w.1
                   let y := (v i).2-w.2
                   a * (ux d e x y)^2 + ux D E x y * (b*ux d e x y+c*ux D E x y+z) = 0) :
    a ≠ 0 := by
  intro ha
  have l := linear_few h w D E 0 (nz.imp_right Or.inl)
  have m := linear_few h w (b*d+c*D) (b*e+c*E) z (Or.inr (Or.inr zn))
  refine (not_le_of_gt hs) (le_trans (card_le_card ?_) ((card_union_le ..).trans
    ((Nat.add_le_add l m).trans (by omega))))
  intro i hi
  have t := he i hi
  simp only [ha,zero_mul,zero_add,mul_eq_zero] at t
  simp only [mem_union,mem_filter,mem_univ,true_and,add_zero]
  unfold ux at t ⊢
  exact t.imp_right (fun e' => by linear_combination e')

end Larger

end OddSecants
