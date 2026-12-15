import TinyFrequency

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

theorem prob_power (f : F → F) (g i t : F) :
    prob f g i t = ∏ u, dist t u ^ freq f g i u := by
  rw [prob,← prod_fiberwise _ (sl f g i)]
  refine prod_congr rfl ?_
  intro u _
  unfold freq
  rw [← prod_const]
  exact prod_congr rfl fun _ he => by rw [(mem_filter.mp he).2]

structure Trace (f : F → F) (g i m : F) (d : F) : Prop where
  miss : ∀ j, sl f g i j ≠ d
  ne : d ≠ m
  value : ∀ t, t ≠ d → prob f g i t * (t-d) = normD t * dist t m

theorem once.trace (h : once f g i m) : ∃ d, Trace f g i m d := by
  obtain ⟨d,ne,e⟩ := h.miss
  refine ⟨d,?_,ne,?_⟩
  · intro j hj
    have p : 0 < freq f g i d := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    have a := e d
    simp only [ne,ite_false,ite_true] at a
    omega
  intro t ht
  have r := prod_congr (s₁:=univ) rfl
    (fun u _ => congrArg (fun a : ℕ => dist t u ^ a) (e u))
  simp only [pow_add,pow_one,pow_ite,pow_zero,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] at r
  rw [prob_power,show t-d = dist t d by simp [dist,ht]]
  exact r

def row (f : F → F) (t i : F) := f i-t*i

def column (f : F → F) (t b : F) := univ.filter (fun j => row f t j = b)

omit [Fintype F] in
theorem sl_row (ij : i ≠ j) : sl f g i j = t ↔ row f t j = row f t i := by
  rw [sl,if_neg ij,div_eq_iff (sub_ne_zero.mpr ij)]
  unfold row
  constructor <;> intro h <;> linear_combination -h

theorem freq_column (f : F → F) (g i t : F) :
    freq f g i t + 1 = (column f t (row f t i)).card + if g=t then 1 else 0 := by
  rw [freq,column,card_filter,card_filter,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j : F => if row f t j = row f t i then 1 else 0) (mem_univ i)]
  have e := sum_congr (s₁:=univ.erase i) rfl (fun j hj =>
    (if_congr (sl_row (f:=f) (t:=t) (g:=g) (Ne.symm (mem_erase.mp hj).1))
      rfl rfl : (if sl f g i j = t then (1:ℕ) else 0) = (if row f t j = row f t i then 1 else 0)))
  rw [e,sl,if_pos rfl,if_pos rfl]
  omega

end Small

end OddSecants
