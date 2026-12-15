import EqNodes
noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

def mSlope (i : ι) := (P.L.line i).coeff 1

theorem mSlope_inj : Function.Injective P.mSlope := by
  intro i j h
  by_contra ne
  have n := leadingCoeff_ne_zero.mpr (P.L.res_nonzero {j} i (by simp [ne]))
  simp only [prod_singleton,leadingCoeff,P.L.sep ne,coeff_sub] at n
  exact n (sub_eq_zero.mpr h)

theorem at_pair {z : K × K} {i k : ι} (hi : i ∈ P.through z) (hk : k ∈ P.through z)
    (ne : i ≠ k) : P.L.line i-P.L.line k =
    C (P.mSlope i-P.mSlope k)*(X-C z.1) := by
  obtain ⟨c,_,e⟩ := Graphs.factor_linear (P.L.sep ne) (a:=z.1)
    (by rw [eval_sub];exact sub_eq_zero.mpr ((P.through_iff.mp hi).trans (P.through_iff.mp hk).symm))
  have eq := congrArg (fun p : K[X] => p.coeff 1) e
  simp [mul_sub] at eq
  rw [e]
  unfold mSlope
  rw [eq]

def outside (z : K × K) := ∏ k ∈ univ \ P.through z, (z.2 - P.val k z.1)

theorem local_H {z : K × K} (hz : P.wt z = 4) {i : ι} (hi : i ∈ P.through z) :
    ∃ b : K[X], P.H i = (X-C z.1)^3 * b ∧
      b.eval z.1 = P.outside z * nodeProd (P.through z) P.mSlope i := by
  let l := fun k => P.L.line i - P.L.line k
  let D := nodeProd (P.through z) P.mSlope i
  refine ⟨(∏ k ∈ univ \ P.through z,l k) * C D, ?_, ?_⟩
  · have e : (univ.erase i) \ ((P.through z).erase i) = univ \ P.through z := by
      ext k
      by_cases h : k=i <;> simp [h,hi]
    have hd : (P.through z).erase i ⊆ univ.erase i := by
      intro k hk
      exact mem_erase.mpr ⟨(mem_erase.mp hk).1,mem_univ _⟩
    have loc : (∏ k ∈ (P.through z).erase i,l k) = C D * (X-C z.1)^3 := by
      rw [prod_congr rfl (g:=fun k => C (P.mSlope i-P.mSlope k)*(X-C z.1))
        (fun k hk => P.at_pair hi (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm),
        prod_mul_distrib,← map_prod,prod_const,card_erase_of_mem hi,
        show (P.through z).card = 4 from hz]
      rfl
    change (∏ k ∈ univ.erase i,l k) = _
    rw [← prod_sdiff hd,e,loc]
    ring
  rw [eval_mul,eval_C,eval_prod]
  unfold outside
  congr 1
  apply prod_congr rfl
  intro k _
  dsimp [l]
  rw [eval_sub]
  exact congrArg (· - P.val k z.1) (P.through_iff.mp hi)

theorem local_ratio {g u : Bi K} (fit : P.data.fit univ g u)
    {z : K × K} (hz : z ∈ P.rich) (h4 : P.wt z = 4)
    {i : ι} (hi : i ∈ P.through z) {a : K} (e : u.eval (P.L.line i) = C a * (X-C z.1)^4) :
    a * ((sepPoly (P.A.erase z.1)).eval z.1)^2 =
      (nodeProd (P.through z) P.mSlope i)^2 *
        ((P.outside z)^2 * (g.eval (C z.2)).eval z.1) := by
  have s := fit i (mem_univ _)
  change P.T i ^ 2 * u.eval (P.L.line i) - P.D i ^ 2 * g.eval (P.L.line i) = 0 at s
  have se : (sepPoly P.A)^2 * u.eval (P.L.line i) =
      (P.H i)^2 * g.eval (P.L.line i) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (P.T_ne i))
    rw [← mul_assoc,← mul_assoc,← mul_pow (P.T i) (P.H i),mul_comm (P.T i) (P.H i),P.identity,mul_pow]
    linear_combination (sepPoly P.A)^2 * s
  obtain ⟨b,hb,be⟩ := P.local_H h4 hi
  rw [sep_pop (P.mem_rich.mp hz).1,e,hb] at se
  have ca : C a * sepPoly (P.A.erase z.1)^2 = b^2 * g.eval (P.L.line i) := by
    apply mul_left_cancel₀ (pow_ne_zero 6 (X_sub_C_ne_zero z.1))
    linear_combination se
  have y := congrArg (eval z.1) ca
  have t := eval_same (show (P.L.line i).eval z.1 = (C z.2).eval z.1 by
    rw [eval_C];exact P.through_iff.mp hi) g
  simp only [eval_mul,eval_C,eval_pow,be,t] at y
  linear_combination y
end Pencil
end OddSecants
