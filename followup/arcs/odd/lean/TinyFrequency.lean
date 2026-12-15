import EqClassification
import TripleModels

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

def sl (f : F → F) (g i j : F) : F :=
  if i=j then g else (f i-f j)/(i-j)

def freq (f : F → F) (g i t : F) : ℕ :=
  (univ.filter fun j => sl f g i j = t).card

def once (f : F → F) (g i m : F) : Prop :=
  freq f g i m = 2 ∧ ∀ t, t ≠ m → freq f g i t ≤ 1

def dist (t u : F) : F := if t = u then 1 else t-u
def normD (t : F) := ∏ u, dist t u
def prob (f : F → F) (g i t : F) := ∏ j, dist t (sl f g i j)

omit [Fintype F] in
theorem dist_ne (t u : F) : dist t u ≠ 0 := by
  unfold dist
  split
  · exact one_ne_zero
  exact sub_ne_zero.mpr (by assumption)

theorem normD_ne (t : F) : normD t ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => dist_ne _ _

theorem prob_ne (f : F → F) (g i t : F) : prob f g i t ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => dist_ne _ _

theorem normD_same (t u : F) : normD t = normD u := by
  refine Fintype.prod_equiv (Equiv.addRight (u-t)) _ _ ?_
  intro x
  change dist t x = dist u (x+(u-t))
  have e : u=x+(u-t) ↔ t=x := by constructor <;> intro h <;> linear_combination h
  simp only [dist,e]
  split <;> ring

variable {f : F → F} {g i j m : F}

theorem freq_sum (f : F → F) (g i : F) : ∑ t, freq f g i t = Fintype.card F := by
  simpa [freq] using sum_fiberwise univ (sl f g i) (fun _ => (1:ℕ))

theorem once.miss (h : once f g i m) :
    ∃ d : F, d ≠ m ∧ ∀ t, freq f g i t + (if t=d then 1 else 0) =
        1 + (if t=m then 1 else 0) := by
  let A := univ.filter fun t => freq f g i t = 0
  have e (t : F) : freq f g i t + (if freq f g i t = 0 then 1 else 0) =
        1+(if t=m then 1 else 0) := by
    by_cases ht : t=m
    · simp [ht,h.1]
    rw [if_neg ht]
    have := h.2 _ ht
    split <;> omega
  have r := sum_congr (s₁:=univ) rfl (fun t _ => e t)
  rw [sum_add_distrib,sum_add_distrib,freq_sum,← card_filter,sum_ite_eq'] at r
  have size : A.card = 1 := by
    simp only [mem_univ,ite_true,sum_const,card_univ,smul_eq_mul,mul_one] at r
    exact Nat.add_left_cancel r
  obtain ⟨d,hd⟩ := card_eq_one.mp size
  have E (t) : freq f g i t = 0 ↔ t=d := by simpa [A] using (show t ∈ A ↔ t ∈ ({d}:Finset F) by rw [hd])
  exact ⟨d,fun r => by have := (E m).mpr r.symm;rw [h.1] at this;contradiction,
    fun t => by simpa only [E] using e t⟩

end Small

end OddSecants
