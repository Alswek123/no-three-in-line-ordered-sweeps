import TinyTwo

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

theorem sum_zero (ht : (2:F) ≠ 0) : ∑ x : F, x = 0 := by
  have e : ∑ x : F, (-x) = ∑ x : F, x :=
    Fintype.sum_equiv (Equiv.neg F) _ _ (fun _ => rfl)
  rw [sum_neg_distrib] at e
  apply mul_left_cancel₀ ht
  linear_combination -e

omit [Fintype F] in
theorem mid_row (p : row f m i = b) (q : row f m j = b) (r : row f m k = b)
    (e : i+j=2*k) (t : F) : row f t i + row f t j = 2*row f t k := by
  unfold row at *
  linear_combination p+q-2*r+(m-t)*e

theorem nine_sum (ht : (2:F) ≠ 0) (hq : Fintype.card F = 9)
    (hf : Function.Bijective f) (size : (column f t b).card = 4)
    {u v : F} (ij : i ≠ j) (iu : i ≠ u) (iv : i ≠ v) (ik : i ≠ k)
    (ju : j ≠ u) (jv : j ≠ v) (jk : j ≠ k) (uv : u ≠ v) (uk : u ≠ k) (vk : v ≠ k)
    (di : row f t i ≠ b) (dj : row f t j ≠ b) (du : row f t u ≠ b)
    (dv : row f t v ≠ b) (dk : row f t k ≠ b)
    (e : row f t i + row f t j = 2*row f t k)
    (r : row f t u + row f t v = 2*row f t k) : False := by
  have s : (univ : Finset F) \ column f t b = {i,j,u,v,k} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,column,di,dj,du,dv,dk]
    rw [card_sdiff (subset_univ _),card_univ,hq,size]
    simp [ij,iu,iv,ik,ju,jv,jk,uv,uk,vk]
  have z : ∑ x : F,(row f t x-b) = 0 := by
    have sf : ∑ x : F,f x = 0 := (Fintype.sum_equiv (Equiv.ofBijective f hf) f id
      (fun _ => rfl)).trans (sum_zero ht)
    simp only [row,sum_sub_distrib,← mul_sum,sf,sum_zero ht,sum_const,card_univ,nsmul_eq_mul,
      cast_zero,zero_mul,mul_zero,sub_zero]
    rw [← mul_sum,sum_zero ht,mul_zero,sub_zero]
  have c := sum_sdiff (f:=fun x => row f t x-b) (subset_univ (column f t b))
  have hz : ∑ x ∈ column f t b, (row f t x-b) = 0 :=
    sum_eq_zero fun _ hx => sub_eq_zero.mpr (mem_filter.mp hx).2
  rw [z,hz,add_zero,s] at c
  simp [ij,iu,iv,ik,ju,jv,jk,uv,uk,vk] at c
  have n : (9:F) = 0 := by simpa [hq] using cast_zero F
  apply mul_ne_zero (mul_ne_zero ht ht) (sub_ne_zero.mpr dk)
  linear_combination (row f t k-b)*n-c+e+r

end Small

end OddSecants
