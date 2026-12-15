import TinyPermutation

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

theorem pair_column (h : once f g i m) (ij : i ≠ j)
    (he : row f t j = row f t i) (ne : t ≠ m) :
    column f t (row f t i) = {i,j} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (by simp [column]) (singleton_subset_iff.mpr (by simp [column,he]))
  rw [card_insert_of_not_mem (by simp [ij]),card_singleton]
  have := freq_column f g i t
  have := h.2 t ne
  omega

theorem product_sign (hi : once f g i m) (ij : i ≠ j)
    (he : row f t j = row f t i) (tm : t ≠ m) (tn : t ≠ n)
    {d e : F} (a : Trace f g i m d) (b : Trace f g j n e) :
    (t-m)*(t-e)+(t-n)*(t-d) = 0 := by
  have p := pair_prob ij rfl he (pair_column hi ij he tm) g
  have h := a.value t (by rw [← (sl_row ij).mpr he];exact a.miss _)
  have k := b.value t (by rw [← (sl_row ij.symm).mpr he.symm];exact b.miss _)
  rw [p,normD_value,dist,if_neg tm] at h
  rw [normD_value,dist,if_neg tn] at k
  linear_combination (t-e)*h + (t-d)*k

theorem relation (ht : (2:F) ≠ 0) (hf : Function.Bijective f)
    (hi : once f 0 i m) (hj : once f 0 j n) (ij : i ≠ j)
    (he : row f t j = row f t i) (tm : t ≠ m) (tn : t ≠ n) : t^2 = m*n := by
  have h := product_sign hi ij he tm tn (opposite_miss hf hi) (opposite_miss hf hj)
  apply mul_left_cancel₀ ht
  linear_combination h

theorem midpoint (hf : Function.Bijective f) (hi : once f 0 i m) (hj : once f 0 j m)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (pi : row f m i = b) (pj : row f m j = b) (pk : row f m k = b) :
    i+j = 2*k := by
  have e : column f m b = {i,j,k} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (by simp [column,pi]) (insert_subset (by simp [column,pj])
        (singleton_subset_iff.mpr (by simp [column,pk])))
    have c := freq_column f 0 i m
    rw [pi,hi.1] at c
    rw [card_insert_of_not_mem (by simp [ij,ik]),card_insert_of_not_mem (by simp [jk]),card_singleton]
    omega
  have a := opposite_miss hf hi
  have z := opposite_miss hf hj
  refine triple_prob ij ik jk pi pj e 0 ?_
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm a.ne))
  rw [a.value _ (Ne.symm a.ne),z.value _ (Ne.symm z.ne)]

end Small

end OddSecants
