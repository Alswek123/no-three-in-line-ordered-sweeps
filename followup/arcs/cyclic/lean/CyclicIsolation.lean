import CyclicMoments

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


variable {I F A : Type*} [Field F] [Fintype F] [Fintype I]

def Isolates (v : I → A) (w : I → F × F) : Prop :=
  ∀ i j, i ≠ j → v i = v j → ∃ l, affThrough w l = {i,j}

def seats (s : Finset I) (i j : I) : ℤ :=
  if i ≠ j ∧ s = {i,j} then 1 else 0

omit [Fintype I] in
theorem seats_nonneg (s : Finset I) (i j : I) : 0 ≤ seats s i j := by
  unfold seats
  split <;> decide

theorem line_capacity (s : Finset I) (r : ℤ) :
    deviation r 2 * (∑ i, ∑ j, seats s i j) ≤ 2 * deviation r s.card := by
  by_cases h : ∃ i j, i ≠ j ∧ s = {i,j}
  · obtain ⟨a,b,ne,rfl⟩ := h
    have bound (i j : I) : seats {a,b} i j ≤
        (if i = a then (if j = b then (1:ℤ) else 0) else 0) +
        (if i = b then (if j = a then (1:ℤ) else 0) else 0) := by
      unfold seats
      split_ifs <;> try decide
      all_goals
        have t : i ≠ j ∧ ({a,b} : Finset I) = {i,j} := by assumption
        have u : a ∈ ({i,j} : Finset I) := t.2 ▸ (show a ∈ ({a,b} : Finset I) by simp)
        have w : b ∈ ({i,j} : Finset I) := t.2 ▸ (show b ∈ ({a,b} : Finset I) by simp)
        simp only [mem_insert,mem_singleton] at u w
        rcases u with u|u <;> rcases w with w|w <;> subst_vars <;> simp_all
    have k := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => bound i j
    simp only [sum_add_distrib,sum_ite_irrel] at k
    simp at k
    have sc : ({a,b} : Finset I).card = 2 := by simp [ne]
    rw [sc]
    push_cast
    exact (mul_le_mul_of_nonneg_left k (dev_nonneg r 2)).trans_eq (by ring)
  have z (i j : I) : seats s i j = 0 := if_neg fun e => h ⟨i,j,e⟩
  simp only [z,sum_const_zero,mul_zero]
  exact mul_nonneg (by decide) (dev_nonneg _ _)

theorem isolation_bound {v : I → A} {w : I → F × F} (h : Isolates v w)
    (r : ℤ) (size : (Fintype.card I : ℤ) = r * Fintype.card F) :
    (r-1)*(r-2)*collisions v ≤
      2*(r*Fintype.card F*((Fintype.card F : ℤ)-r)+Fintype.card F*collisions w) := by
  have k (i j : I) : (if i ≠ j ∧ v i = v j then (1:ℤ) else 0) ≤
      ∑ l, seats (affThrough w l) i j := by
    split
    · rename_i b
      obtain ⟨l,hl⟩ := h i j b.1 b.2
      have le := single_le_sum (s:=univ) (f:=fun t => seats (affThrough w t) i j)
        (fun t _ => seats_nonneg _ _ _) (mem_univ l)
      exact (show (1:ℤ) = seats (affThrough w l) i j from (if_pos ⟨b.1,hl⟩).symm).trans_le le
    exact sum_nonneg fun l _ => seats_nonneg _ _ _
  have b := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => k i j
  rw [← coll_eq] at b
  conv_rhs at b => enter [2,i]; rw [sum_comm]
  rw [sum_comm] at b
  have z := mul_le_mul_of_nonneg_left b (dev_nonneg r 2)
  rw [mul_sum] at z
  rw [← sum_dev w r size,mul_sum,show (r-1)*(r-2)=deviation r 2 by unfold deviation;ring]
  exact z.trans (sum_le_sum fun l _ => line_capacity (affThrough w l) r)

end CyclicTriples
