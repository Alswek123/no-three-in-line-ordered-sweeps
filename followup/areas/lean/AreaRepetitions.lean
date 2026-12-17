import AreaCounts
import AreaMixed

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable [Fintype I] [Fintype K]

def reps (v : I → K) := (univ : Finset (I × I)).filter (fun a => a.1 ≠ a.2 ∧ v a.1 = v a.2)

theorem lower (v : I → K) :
    2*Fintype.card I ≤ (reps v).card + 2*Fintype.card K := by
  have e : (reps v).card + Fintype.card I = ∑ i, (fiber v (v i)).card := by
    have u : (reps v).card =
        ∑ i, ∑ j, if i ≠ j ∧ v i = v j then 1 else 0 := by
      rw [← Fintype.sum_prod_type' (f:=fun i j => if i ≠ j ∧ v i = v j then (1:ℕ) else 0)]
      simp only [sum_boole,Nat.cast_id,reps]
    have k (i : I) : (∑ j, if i ≠ j ∧ v i = v j then 1 else 0) + 1 =
        (fiber v (v i)).card := by
      have m : (univ.filter fun j => i ≠ j ∧ v i = v j) = (fiber v (v i)).erase i := by
        ext j
        simp [mem_fiber,ne_comm,eq_comm]
      rw [sum_boole,Nat.cast_id,m,card_erase_add_one (mem_fiber.mpr rfl)]
    have s := sum_congr (s₁:=univ) rfl (fun i _ => k i)
    simpa only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,← u] using s
  rw [fiber_energy] at e
  have aux (n : ℕ) : 3*n ≤ n^2+2 := by
    by_cases h : 2 ≤ n
    · nlinarith
    interval_cases n <;> norm_num
  have z := sum_le_sum (s:=univ) (fun c _ => aux (fiber v c).card)
  rw [← mul_sum,total,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at z
  omega

namespace Remainder

def codes (c : C) : Finset (C × C) :=
  univ.filter (fun x : C × C => x.1 ≠ c ∧ x.2 ≠ c ∧ x.1 ≠ x.2)

theorem codes_size : ∀ c, (codes c).card = 6 := by decide +kernel

end Remainder

end LatticeAreas
