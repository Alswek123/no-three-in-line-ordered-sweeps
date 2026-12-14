import ArcSpacing
import ArcAccounts
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval
noncomputable section
open Finset
namespace ArcLift
variable {p : ℕ} [Fact p.Prime]

/-! Integer levels, real coordinates and the count of representatives. -/

def centered (p n i : ℕ) : ℝ := ((i:ℝ)-((n:ℝ)-1)/2)/(p:ℝ)
def translate (p : ℕ) (c : ℝ) (i : ℤ) : ℝ := ((i:ℝ)+c)/p
def levels (p n : ℕ) (a : ZMod p) := fiber (range n) (fun i => (i : ZMod p)) a

lemma prime_pos (p : ℕ) [Fact p.Prime] : 0 < p := (Fact.out : Nat.Prime p).pos

lemma separation {x y : ℤ} (h : (x:ZMod p) = (y:ZMod p)) (lt : x < y) :
    (p:ℝ) ≤ (y:ℝ)-x := by
  have h' := Int.le_of_dvd (sub_pos.mpr lt) ((ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp h)
  exact_mod_cast h'

lemma axis_space (n : ℕ) {T : Finset ℕ} {a : ZMod p}
    (sub : ∀ i ∈ T, (i:ZMod p) = a) : Spaced T (centered p n) := by
  intro x hx y hy h
  have e : ((x:ℤ):ZMod p) = ((y:ℤ):ZMod p) := by
    push_cast
    exact (sub x hx).trans (sub y hy).symm
  have k := separation e (by exact_mod_cast h)
  push_cast at k
  have hp : 0 < (p:ℝ) := by exact_mod_cast prime_pos p
  unfold centered
  field_simp
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma line_space (c : ℝ) {T : Finset ℤ} {a : ZMod p}
    (sub : ∀ i ∈ T, (i:ZMod p) = a) : Spaced T (translate p c) := by
  intro x hx y hy h
  have k := separation ((sub x hx).trans (sub y hy).symm) h
  have hp : 0 < (p:ℝ) := by exact_mod_cast prime_pos p
  unfold translate
  field_simp
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma levels_card (n : ℕ) (a : ZMod p) :
    (levels p n a).card = n/p + if a.val < n%p then 1 else 0 := by
  let k := n/p + if a.val < n%p then 1 else 0
  have iff' (j : ℕ) : j < k ↔ a.val + p*j < n := by
    have h := Nat.mod_add_div n p
    have hp := prime_pos p
    have hd := Nat.mod_lt n hp
    have hv := a.val_lt
    dsimp only [k]
    constructor
    · intro e
      rcases lt_or_ge j (n/p) with l|l
      · have z := Nat.mul_le_mul_left p (show j+1 ≤ n/p from l)
        rw [Nat.mul_add,Nat.mul_one] at z
        omega
      · split at e
        next alt =>
          have hj : j = n/p := by omega
          rw [hj]
          omega
        next => omega
    · intro e
      rcases lt_or_ge (n/p) j with l|l
      · have z := Nat.mul_le_mul_left p (show n/p+1 ≤ j from l)
        rw [Nat.mul_add,Nat.mul_one] at z
        omega
      · split
        next => omega
        next h' =>
          by_contra! h''
          have hj : j = n/p := by omega
          rw [hj] at e
          omega
  change (levels p n a).card = k
  symm
  rw [← card_range k]
  refine card_bij (fun j _ => a.val+p*j) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((iff' j).mp (mem_range.mp hj)),by simp⟩
  · intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left (prime_pos p) (Nat.add_left_cancel e)
  · intro b hb
    obtain ⟨bn,ba⟩ := mem_filter.mp hb
    have hv : b%p = a.val := by rw [← ba,ZMod.val_natCast]
    have he : a.val+p*(b/p) = b := by rw [← hv,Nat.mod_add_div]
    refine ⟨b/p,mem_range.mpr ((iff' _).mpr ?_),he⟩
    rw [he]
    exact mem_range.mp bn

lemma full_square_sum (n : ℕ) (a : ℝ) :
    (∑ i ∈ range n, ((i:ℝ)-a)^2) = (n:ℝ)^3/3-(n:ℝ)^2/2+n/6-
      a*n*((n:ℝ)-1)+n*a^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

lemma full_moment (n : ℕ) :
    12*(∑ i ∈ range n, (centered p n i)^2) ≤ (p:ℝ)*((n:ℝ)/p)^3 := by
  unfold centered
  simp only [div_pow]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [full_square_sum]
  have hp : (0:ℝ) < p := by exact_mod_cast prime_pos p
  rw [← mul_assoc,← mul_assoc]
  simp only [← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 0 ≤ (n:ℝ)*p^3 by positivity]

lemma vacant (n : ℕ) (a : ZMod p) :
    ((n/p:ℕ):ℝ)^3 - (n/p:ℕ) ≤
      12*∑ i ∈ levels p n a, (centered p n i)^2 := by
  have sp := axis_space n (T:=levels p n a) (a:=a) (fun i hi => (mem_filter.mp hi).2)
  have h := moment_one sp
  rw [levels_card] at h
  split at h
  · push_cast at h
    linarith only [h, sq_nonneg ((n/p:ℕ):ℝ),show 0 ≤ ((n/p:ℕ):ℝ) by positivity]
  · simpa using h

end ArcLift
