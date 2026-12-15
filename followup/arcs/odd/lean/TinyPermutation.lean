import TinyFactors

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

theorem normD_value (t : F) : normD t = -1 := by
  have h : ∏ j ∈ (univ : Finset F).erase 1, dist 0 j = 1 := by
    apply prod_involution (fun x _ => x⁻¹)
    · intro a _
      by_cases e : a=0
      · simp [dist,e]
      simp [dist,Ne.symm e,e]
    · intro a ha h e
      have n : a ≠ 0 := by rintro rfl; simp [dist] at h
      have d : a*a=1 := by nth_rw 1 [← e];exact inv_mul_cancel₀ n
      have s : a = -1 := (eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [sq,d,one_pow])).resolve_left
        (mem_erase.mp ha).1
      simp [dist,s] at h
    · simp
    · intro a ha
      simpa using (mem_erase.mp ha).1
  rw [normD_same t 0,normD,← mul_prod_erase _ _ (mem_univ (1:F)),h]
  simp [dist]

theorem prob_zero (hf : Function.Bijective f) (i : F) :
    prob f 0 i 0 = 1 := by
  have e : column f 0 (row f 0 i) = {i} := by
    ext x; simp [column,row,hf.injective.eq_iff]
  have d : common f 0 0 (row f 0 i) = normD 0 := by
    rw [common,show dist (0:F) 0=1 by simp [dist],one_mul]
    let e := (Equiv.ofBijective f hf).trans (Equiv.subLeft (f i))
    refine Fintype.prod_equiv e _ _ ?_
    intro x
    change dist _ _ = dist 0 (f i-f x)
    simp [row,dist,eq_comm,sub_eq_zero]
  have h := factor_prob (g:=(0:F)) (show row f 0 i = row f 0 i from rfl)
  rw [e,d,prod_singleton,normD_value,normD_value] at h
  simpa [dist] using h

theorem zero_slope (hf : Function.Bijective f) (h : once f 0 i m) : m ≠ 0 := by
  rintro rfl
  have e : column f 0 (row f 0 i) = {i} := by
    ext x; simp [column,row,hf.injective.eq_iff]
  have t := freq_column f 0 i 0
  rw [e,h.1] at t
  simp at t

theorem opposite_miss (hf : Function.Bijective f) (h : once f 0 i m) :
    Trace f 0 i m (-m) := by
  obtain ⟨d,u⟩ := h.trace
  have ht : (0:F) ≠ d := by simpa [sl] using u.miss i
  have v := u.value 0 ht
  rw [prob_zero hf,normD_value,dist,if_neg (Ne.symm (zero_slope hf h))] at v
  have : d = -m := by linear_combination -v
  exact this ▸ u

end Small

end OddSecants
