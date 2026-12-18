import DenseBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Dense
open Finset
noncomputable section

/-- Ordered pairs, excluding the diagonal, with primitive height at most H. -/
def shortPairs (S : Finset (ℕ × ℕ)) (H : ℕ) :=
  (S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ height z.1 z.2 ≤ H

/-- The unordered count A_S(H), represented exactly in the reals. -/
def heightCount (S : Finset (ℕ × ℕ)) (H : ℕ) : ℝ :=
  (shortPairs S H).card / (2:ℝ)

def hit (j : ℕ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  if z.1 ≠ z.2 ∧ height z.1 z.2 ≤ j then 1 else 0

lemma hit_sum (S : Finset (ℕ × ℕ)) (H : ℕ) :
    (∑ z ∈ S ×ˢ S, hit H z) = 2 * heightCount S H := by
  unfold heightCount shortPairs hit
  rw [sum_boole]
  ring

lemma height_symm (a b : ℕ × ℕ) : height a b = height b a := by
  unfold height
  rw [Nat.dist_comm a.1 b.1, Nat.dist_comm a.2 b.2]

/-- One lexicographically oriented pair for each unordered pair counted. -/
theorem heightCount_unordered (S : Finset (ℕ × ℕ)) (H : ℕ) :
    heightCount S H =
    ↑((S ×ˢ S).filter fun z =>
      (z.1.1 < z.2.1 ∨ (z.1.1 = z.2.1 ∧ z.1.2 < z.2.2)) ∧ height z.1 z.2 ≤ H).card := by
  let f (a b : ℕ × ℕ) : ℝ :=
    if (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) ∧ height a b ≤ H then 1 else 0
  have point (a b : ℕ × ℕ) : hit H (a,b) = f a b + f b a := by
    simp only [hit, f, height_symm b a]
    by_cases e : a = b
    · subst b; simp
    have ne : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
      by_contra! hn
      exact e (Prod.ext hn.1 hn.2)
    simp only [ne_eq,e,not_false_eq_true,true_and]
    split_ifs <;> first | omega | norm_num
  have total := hit_sum S H
  rw [sum_product] at total
  simp_rw [point, sum_add_distrib] at total
  rw [sum_comm (f := fun a b => f b a)] at total
  rw [← sum_boole, sum_product]
  change heightCount S H = ∑ a ∈ S, ∑ b ∈ S, f a b
  linarith only [total]

lemma height_pos {a b : ℕ × ℕ} (h : a ≠ b) : 0 < height a b := by
  unfold height
  by_cases e : a.1 = b.1
  · have p := Nat.dist_pos_of_ne (show a.2 ≠ b.2 from fun z => h (Prod.ext e z))
    exact Nat.div_pos ((Nat.gcd_le_right _ p).trans (le_max_right _ _))
      (Nat.gcd_pos_of_pos_right _ p)
  · have p := Nat.dist_pos_of_ne e
    exact Nat.div_pos ((Nat.gcd_le_left _ p).trans (le_max_left _ _))
      (Nat.gcd_pos_of_pos_left _ p)

lemma height_le {n : ℕ} {S : Finset (ℕ × ℕ)} (hb : InBoard n S)
    {a b : ℕ × ℕ} (ha : a ∈ S) (hb' : b ∈ S) : height a b ≤ n := by
  obtain ⟨x,y⟩ := hb a ha
  obtain ⟨u,v⟩ := hb b hb'
  exact (Nat.div_le_self _ _).trans (by unfold Nat.dist; omega)

lemma pair_abel (a b : ℕ × ℕ) {n : ℕ} (hn : height a b ≤ n) :
    weight a b = hit n (a,b) * (n:ℝ)⁻¹ +
      ∑ j ∈ Ico 1 n, hit j (a,b) * ((j:ℝ)⁻¹ - (↑(j+1):ℝ)⁻¹) := by
  by_cases h : a = b
  · subst b; simp [hit,weight,height]
  have hp := height_pos h
  have filt : (Ico 1 n).filter (fun j => height a b ≤ j) = Ico (height a b) n := by
    ext j
    simp only [mem_filter, mem_Ico]
    omega
  have t := sum_Ico_sub (fun i : ℕ => -(i:ℝ)⁻¹) hn
  simp only [show ∀ i : ℕ, -(↑(i+1):ℝ)⁻¹ - -(i:ℝ)⁻¹ =
      (i:ℝ)⁻¹ - (↑(i+1):ℝ)⁻¹ by intro i; ring] at t
  simp only [hit,h,ne_eq,not_false_eq_true,true_and,if_pos hn,one_mul,ite_mul,zero_mul]
  rw [← sum_filter, filt, t]
  unfold weight
  ring

/-- Finite summation by parts for the actual ordered-cardinality definition. -/
theorem energy_abel {n : ℕ} {S : Finset (ℕ × ℕ)} (hb : InBoard n S) :
    energy S = heightCount S n / n +
      ∑ j ∈ Ico 1 n, heightCount S j / ((j:ℝ)*(j+1)) := by
  let f (j : ℕ) := (j:ℝ)⁻¹ - (↑(j+1):ℝ)⁻¹
  have t : (∑ z ∈ S ×ˢ S, weight z.1 z.2) =
      ∑ z ∈ S ×ˢ S, (hit n z * (n:ℝ)⁻¹ + ∑ j ∈ Ico 1 n, hit j z * f j) := by
    apply sum_congr rfl
    rintro ⟨a,b⟩ hm
    exact pair_abel a b (height_le hb (mem_product.mp hm).1 (mem_product.mp hm).2)
  rw [sum_product, sum_add_distrib, ← sum_mul, hit_sum,
    sum_comm (s := S ×ˢ S) (t := Ico 1 n)] at t
  simp_rw [← sum_mul, hit_sum] at t
  have part : (∑ j ∈ Ico 1 n, 2 * heightCount S j * f j) =
      2 * ∑ j ∈ Ico 1 n, heightCount S j / ((j:ℝ)*(j+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have jp : 0 < j := (mem_Ico.mp hj).1
    unfold f
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
  unfold energy
  rw [t,part]
  ring

lemma reciprocal_tail {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ Ico 1 n, 1 / ((j:ℝ)+1)) ≤ Real.log n := by
  induction n with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 0
    · subst j; simp
    have jp : (0:ℝ) < j := by positivity
    have l := Real.log_le_sub_one_of_pos (show 0 < (j:ℝ)/(j+1) by positivity)
    rw [Real.log_div jp.ne' (by positivity)] at l
    rw [sum_Ico_succ_top (by omega), Nat.cast_succ]
    have e : (j:ℝ)/(j+1) + 1/(j+1) = 1 := by field_simp
    linarith only [e,l,ih (by omega)]

theorem energy_le_of_counts {n : ℕ} {S : Finset (ℕ × ℕ)} {D : ℝ}
    (hb : InBoard n S) (hn : 0 < n) (hd : 0 ≤ D)
    (bound : ∀ j : ℕ, 1 ≤ j → j ≤ n → heightCount S j ≤ D * j) :
    energy S ≤ D * (1 + Real.log n) := by
  have np : (0:ℝ) < n := by positivity
  have top : heightCount S n / n ≤ D := (div_le_iff₀ np).mpr (bound n hn le_rfl)
  have mid : (∑ j ∈ Ico 1 n, heightCount S j / ((j:ℝ)*(j+1))) ≤
      D * ∑ j ∈ Ico 1 n, 1 / ((j:ℝ)+1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨jp,jl⟩ := mem_Ico.mp hj
    have pos : 0 < j := jp
    apply le_trans (div_le_div_of_nonneg_right (bound j jp jl.le) (by positivity))
    exact le_of_eq (by field_simp; ring)
  rw [energy_abel hb, mul_add, mul_one]
  exact add_le_add top (mid.trans (mul_le_mul_of_nonneg_left (reciprocal_tail hn) hd))

theorem exists_height {n : ℕ} {S : Finset (ℕ × ℕ)} {D : ℝ}
    (hb : InBoard n S) (hn : 0 < n) (hd : 0 ≤ D)
    (he : D * (1 + Real.log n) < energy S) :
    ∃ H : ℕ, 1 ≤ H ∧ H ≤ n ∧ D * H < heightCount S H := by
  by_contra! h
  exact not_lt_of_ge (energy_le_of_counts hb hn hd h) he

end
end Dense
