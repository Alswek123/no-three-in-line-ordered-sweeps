import TinyTrace

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}

def common (f : F → F) (g t b : F) := dist t g * ∏ j, dist (row f t j) b

theorem common_ne (f : F → F) (g t b : F) : common f g t b ≠ 0 :=
  mul_ne_zero (dist_ne _ _) (prod_ne_zero_iff.mpr fun _ _ => dist_ne _ _)

omit [Fintype F] in
theorem factor_dist (f : F → F) (g i t j : F) :
    dist t (sl f g i j) * dist i j = (if j=i then dist t g else 1) *
      dist (row f t j) (row f t i) *
      (if row f t j = row f t i then dist i j else 1) := by
  by_cases ij : i=j
  · subst j; simp [sl,dist]
  rw [if_neg (Ne.symm ij),one_mul]
  by_cases e : row f t j = row f t i
  · simp [(sl_row (g:=g) ij).mpr e,dist,e]
  have ne : t ≠ sl f g i j := Ne.symm (mt (sl_row ij).mp e)
  rw [if_neg e,mul_one,dist,if_neg ne,dist,if_neg ij,dist,if_neg e,sl,if_neg ij,sub_mul,
    div_mul_cancel₀ _ (sub_ne_zero.mpr ij)]
  unfold row
  ring

theorem factor_prob (h : row f t i = b) :
    prob f g i t * normD i = common f g t b * ∏ j ∈ column f t b,dist i j := by
  rw [prob,normD,← prod_mul_distrib]
  simp_rw [factor_dist,h,prod_mul_distrib]
  rw [prod_ite_eq',if_pos (mem_univ i),column,prod_filter]
  rfl

theorem pair_prob (ij : i ≠ j) (hi : row f t i = b) (hj : row f t j = b)
    (he : column f t b = {i,j}) (g : F) :
    prob f g i t = -prob f g j t := by
  apply mul_right_cancel₀ (normD_ne i)
  rw [factor_prob hi,neg_mul,normD_same i j,factor_prob hj,he]
  simp [ij,ij.symm,dist]
  ring

theorem triple_prob (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : row f t i = b) (hj : row f t j = b)
    (he : column f t b = {i,j,k}) (g : F)
    (eq : prob f g i t = prob f g j t) : i+j = 2*k := by
  have e := factor_prob (g:=g) hi
  rw [eq,normD_same i j,factor_prob hj,he] at e
  simp only [prod_insert (show i ∉ ({j,k}:Finset F) by simp [ij,ik]),
    prod_insert (show j ∉ ({k}:Finset F) by simp [jk]),prod_singleton,dist,
    ij,ik,jk,ij.symm,if_false,if_true,one_mul,mul_one] at e
  apply mul_left_cancel₀ (mul_ne_zero (common_ne f g t b) (sub_ne_zero.mpr ij))
  linear_combination -e

end Small

end OddSecants
