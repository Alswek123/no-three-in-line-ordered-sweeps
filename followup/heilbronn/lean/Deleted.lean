import Guards
namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {V : Type} [DecidableEq V]

namespace Plan
variable {d : Plan V} {s z : Book V} {i : V} {b : Bool}

def debitAt (d : Plan V) (s : Book V) (L : Finset V) (j : V) :=
  if 0 < s.pay j then s.weight d.m j L else 0

lemma norm_live (hz : d.Reach z) {j : V} (hq : 0 < z.q d.m j)
    {k : V} (hk : k ∈ z.used) (ha : z.aim k j) : z.hit k = false := by
  cases h : z.hit k
  · rfl
  · exact False.elim (ne_of_gt hq (hz.killed hk h ha))

lemma norm_le (hz : d.Reach z) {j : V} (hq : 0 < z.q d.m j) (L : Finset V) :
    z.weight d.m j L ≤ z.q d.m j := by
  unfold Book.q Book.weight
  apply mul_le_mul_of_nonneg_left _ d.pos.le
  apply prod_le_prod
  · intro k _
    split
    · split <;> positivity
    · norm_num
  intro k hk
  by_cases b : z.aim k j
  · have t := norm_live hz hq hk b
    by_cases g : k ∈ L
    · simpa [Book.A,b,t,g] using Real.one_le_exp (hz.fees k hk).1
    · simp [Book.A,b,t,g]
  · simp [Book.A,b]

lemma norm_ge (hz : d.Reach z) (j : V) (L : Finset V) :
    z.q d.m j ≤ z.weight d.m j L * Real.exp (z.total L) := by
  rw [Book.q,Book.weight,Book.weight,Book.total,Real.exp_sum,mul_assoc,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ d.pos.le
  apply prod_le_prod
  · intro k _
    split
    · split <;> positivity
    · norm_num
  intro k hk
  by_cases h : k ∈ L
  · by_cases e : z.aim k j
    · cases y : z.hit k <;> simp [Book.A,h,e,y,(Real.exp_pos _).le]
    · simpa [Book.A,h,e] using Real.one_le_exp (hz.fees k hk).1
  · simp [Book.A,h]

lemma debit_range (hz : d.Reach z) (L : Finset V) {j : V} (hj : j ∈ z.used) :
    0 ≤ d.debitAt z L j ∧ d.debitAt z L j ≤ d.β := by
  unfold debitAt
  split
  · rename_i pos
    have h := hz.bounds j hj
    obtain ⟨s,_,_,_,p,_,_,w⟩ := hz.origin j hj
    have eq : z.q d.m j = z.pay j := by
      rw [p] at pos
      rw [p,prob,if_neg (live pos),Book.q,w]
      rfl
    exact ⟨Book.weight_nonneg d.pos.le _ _ _,
      (norm_le hz (pos.trans_le h.2.2) L).trans (eq.le.trans h.2.1)⟩
  · exact ⟨le_rfl,d.pos.le.trans d.start⟩

lemma debit_increment (hs : d.Reach s) (hi : d.first s i) (L : Finset V) (b : Bool) :
    Real.exp (-s.total L) * d.prob s i ≤ d.debitAt (d.step s i b) L i := by
  unfold debitAt
  rw [skip_weight hi b _ (mem_insert_self _ _)]
  have hp : (d.step s i b).pay i = d.prob s i := by simp [step,Book.put]
  rw [hp]
  split
  · rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
    exact (d.prices s i).2.2.trans (norm_ge hs i L)
  · rename_i h
    rw [le_antisymm (le_of_not_gt h) (d.prices s i).1, mul_zero]

theorem Reach.total_detect (hz : d.Reach z) (L : Finset V) :
    1 - Real.exp (-z.total L) ≤ ∑ j ∈ z.used, if j ∈ L then d.debitAt z L j else 0 := by
  induction hz with
  | start => simp [zeroBook,Book.total]
  | @more s i b hs hi hb ih =>
    have rest : (∑ j ∈ s.used, if j ∈ L then d.debitAt (d.step s i b) L j else 0) =
        ∑ j ∈ s.used, if j ∈ L then d.debitAt s L j else 0 := by
      apply sum_congr rfl
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hi.1 hj
      unfold debitAt
      rw [skip_weight hi b _ (mem_insert_of_mem hj)]
      simp [step,Book.put,Function.update_of_ne ne]
    rw [show (d.step s i b).used = insert i s.used by rfl, sum_insert hi.1, rest]
    have eq : (d.step s i b).total L =
        s.total L + if i ∈ L then fee (d.prob s i) else 0 := Book.put_total hi.1 _
    rw [eq]
    by_cases h : i ∈ L
    · have p := (d.prices s i).2.1.trans d.small
      rw [if_pos h,if_pos h,neg_add,Real.exp_add,Real.exp_neg (fee _),
        exp_fee (by linarith : d.prob s i < 1),inv_inv]
      linarith only [ih,debit_increment hs hi L b]
    · simpa [h] using ih

theorem detect [Fintype V] (z : End d) (L : Finset V) (v : V) :
    1 - Real.exp (-z.val.total L) - d.β ≤ ∑ j ∈ L.erase v, d.debitAt z.val L j := by
  have t := z.property.1.total_detect L
  rw [z.property.2,← sum_filter,filter_mem_eq_inter,univ_inter] at t
  by_cases hv : v ∈ L
  · have e := add_sum_erase L (d.debitAt z.val L) hv
    have a := (debit_range z.property.1 L (j:=v) (by rw [z.property.2]; simp)).2
    linarith
  · rw [erase_eq_of_not_mem hv]
    linarith [d.start,d.pos]

end Plan

end
end Heil
