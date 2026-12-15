import LargePair

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}
variable {a : ℕ} {i j : ι} {w : K × K} {x : K}

namespace Pair
variable (Q : Pair P B a)

abbrev good := active P Q.z

theorem count : Fintype.card ι ≤ Q.good.card + td Q.z := active_card P Q.zn

theorem trim (hi : i ∈ Q.good) :
    sepPoly (P.single i \ B)^2 * Q.u.eval (P.L.line i) =
      P.D i ^ 2 * Q.g.eval (P.L.line i) := by
  have e := Q.fits i hi
  simp only [Data.err,Pencil.data,eval_mul,eval_pow,eval_C,sub_eq_zero] at e
  rw [← T_factor (Q.free i),mul_pow] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 (sep_ne B))
  linear_combination e

theorem both (hi : i ∈ Q.good) :
    Q.g.eval (P.L.line i) ≠ 0 ∧ Q.u.eval (P.L.line i) ≠ 0 := by
  have e := Q.trim hi
  have hn (h : Q.g.eval (P.L.line i) = 0) (k : Q.u.eval (P.L.line i) = 0) : False :=
    not_isUnit_X_sub_C (P.L.line i) (Q.cop (dvd_iff_isRoot.mpr h) (dvd_iff_isRoot.mpr k))
  constructor
  · intro h
    rw [h,mul_zero] at e
    exact hn h ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (sep_ne _)))
  intro h
  rw [h,mul_zero] at e
  exact hn ((mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (P.D_ne _))) h

theorem dividesU (hi : i ∈ Q.good) : P.D i ^ 2 ∣ Q.u.eval (P.L.line i) := by
  have h := coprime_sep (P:=P) (i:=i) (show P.single i \ B ⊆ P.single i from fun _ h => (mem_sdiff.mp h).1)
  exact h.symm.pow.dvd_of_dvd_mul_left ⟨_,Q.trim hi⟩

theorem budget_line (hi : i ∈ Q.good) : 2*(P.single i).card ≤ td Q.u := by
  have h := (natDegree_le_of_dvd (Q.dividesU hi) (Q.both hi).2).trans (td_eval (P.L.small i))
  rwa [natDegree_pow,P.D_deg] at h

theorem poleU (hi : i ∈ Q.good) (hw : i ∈ P.through w) :
    (X-C w.1)^(2*(P.wt w - 2)) ∣ Q.u.eval (P.L.line i) := by
  by_cases h : 3 ≤ P.wt w
  · have ha : w.1 ∈ P.A := by
      obtain ⟨j,hj,l,hl,hne⟩ := one_lt_card.mp (show 1 < (P.through w).card from by
        change 1 < P.wt w;omega)
      exact is_crossing P hne ((P.through_iff.mp hj).trans (P.through_iff.mp hl).symm)
    have hv : (P.linesAt w.1 (P.val i w.1)).card = P.wt w := by rw [P.through_iff.mp hw];rfl
    have t := P.pole ha (i:=i) (by rw [hv];omega) (Q.fits i hi)
    rwa [hv] at t
  rw [show P.wt w-2=0 by omega,mul_zero,pow_zero]
  exact one_dvd _

include Q in
theorem concurrency (w : K × K) : P.wt w ≤ 4*a+2 := by
  by_cases h : ∃ i ∈ Q.good, i ∈ P.through w
  · obtain ⟨i,hi,hw⟩ := h
    have h := (natDegree_le_of_dvd (Q.poleU hi hw) (Q.both hi).2).trans (td_eval (P.L.small _))
    rw [natDegree_pow,natDegree_X_sub_C,mul_one] at h
    have := Q.ud
    omega
  push_neg at h
  have hv : P.through w ⊆ univ \ Q.good :=
    fun i hi => mem_sdiff.mpr ⟨mem_univ _,fun him => h i him hi⟩
  have e := card_le_card hv
  rw [card_sdiff (subset_univ _),card_univ] at e
  have := Q.count
  have := Q.ud
  unfold Pencil.wt
  omega

end Pair

end Larger

end OddSecants
