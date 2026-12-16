import CyclicSlope

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


namespace Row
variable {F : Type*} [Field F] [Fintype F] {f : F → F}

theorem flip_prod (odd : Odd (Fintype.card F)) {i j : F} (ij : i ≠ j) :
    (∏ k ∈ (univ.erase i).erase j, (k-i)) = -(∏ k ∈ (univ.erase i).erase j, (k-j)) := by
  let S := (univ.erase i).erase j
  have invol (k : F) (h : k ∈ S) : i+j-k ∈ S := by
    simp only [S,mem_erase,mem_univ,and_true] at h ⊢
    exact ⟨fun e => h.2 (by linear_combination -e),fun e => h.1 (by linear_combination -e)⟩
  have e : (∏ k ∈ S, (k-i)) = ∏ k ∈ S, (-1:F)*(k-j) :=
    prod_nbij' (fun k => i+j-k) (fun k => i+j-k) invol invol
      (by intros;ring) (by intros;ring) (by intros;ring)
  have os : Odd S.card := by
    rw [show S = (univ.erase i).erase j from rfl,card_erase_of_mem (by simp [ij.symm]),
      card_erase_of_mem (mem_univ _),card_univ]
    have := odd_order odd
    obtain ⟨z,h⟩ := odd
    exact ⟨z-1,by omega⟩
  rw [prod_mul_distrib,prod_const,os.neg_one_pow,neg_one_mul] at e
  exact e

namespace Free
variable (a : Free f)
include a

theorem tangent_sum (odd : Odd (Fintype.card F)) {i j : F} (ij : i ≠ j) :
    a.tangent i + a.tangent j = 2*s f i j := by
  let S := (univ.erase i).erase j
  let m := s f i j
  let P := fun x => ∏ k ∈ S, (s f x k - m)
  have eq : (univ.erase j).erase i = S := by ext; simp [S,and_comm]
  have b := a.run ij
  have c := a.run ij.symm
  rw [eq,sec_flip f i j] at c
  have val : (a.tangent i-m)*P i = (a.tangent j-m)*P j := b.trans c.symm
  have pn : P i ≠ 0 := by
    have n : (∏ t ∈ univ.erase m, (t-m)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun _ h => sub_ne_zero.mpr (mem_erase.mp h).1)
    exact right_ne_zero_of_mul (b ▸ n : (a.tangent i-m)*P i ≠ 0)
  have kx : (∏ k ∈ S,(k-j)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ h => sub_ne_zero.mpr (mem_erase.mp h).1)
  have cross : P i * ∏ k ∈ S,(k-i) = P j * ∏ k ∈ S,(k-j) := by
    unfold P
    rw [← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have kj := (mem_erase.mp hk).1
    have ki := (mem_erase.mp (mem_erase.mp hk).2).1
    unfold m
    linear_combination sec_spec f ki.symm - sec_spec f kj.symm - sec_spec f ij
  rw [flip_prod odd ij,mul_neg,← neg_mul] at cross
  have e := mul_right_cancel₀ kx cross
  rw [← e,mul_neg,← neg_mul] at val
  have z := mul_right_cancel₀ pn val
  change a.tangent i + a.tangent j = 2*m
  linear_combination z

theorem chord (odd : Odd (Fintype.card F)) (i j : F) :
    (a.tangent i+a.tangent j)*(j-i) = 2*(f j-f i) := by
  by_cases e : i = j
  · simp [e]
  rw [a.tangent_sum odd e,mul_assoc,sec_spec f e]

theorem quadratic (odd : Odd (Fintype.card F)) :
    ∃ A B C : F, A ≠ 0 ∧ ∀ x, f x = A*x^2+B*x+C := by
  have nt := odd_char odd
  have e := a.tangent_sum odd (zero_ne_one : (0:F) ≠ 1)
  let A := (a.tangent 1-a.tangent 0)/2
  have k : A*2 = a.tangent 1-a.tangent 0 := div_mul_cancel₀ _ nt
  refine ⟨A,a.tangent 0,f 0,?_,?_⟩
  · intro h
    apply a.misses (zero_ne_one : (0:F) ≠ 1)
    apply mul_left_cancel₀ nt
    rw [h] at k
    linear_combination e + k
  intro x
  apply mul_left_cancel₀ nt
  have t : a.tangent x = a.tangent 0 + 2*A*x := by
    linear_combination a.chord odd 0 x - a.chord odd 1 x - a.chord odd 0 1 - x*k
  linear_combination -a.chord odd 0 x + x*t

theorem not_inj (odd : Odd (Fintype.card F)) (inj : Function.Injective f) : False := by
  obtain ⟨A,B,C,n,e⟩ := a.quadratic odd
  let u := -B/A
  have g : u*A = -B := div_mul_cancel₀ _ n
  have h (x : F) : x = u-x := by
    apply inj
    rw [e,e]
    linear_combination (2*x-u)*g
  have z := h 0
  apply odd_char odd
  linear_combination h 1 - z

end Free
end Row

end CyclicTriples
