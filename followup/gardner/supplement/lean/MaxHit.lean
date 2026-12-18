import MaxParallel
import Mathlib.Tactic.FieldSimp

namespace MCap
open Finset
noncomputable section
variable {p q m n S t : ℕ} {z : Pt}

def aligned (p q : ℕ) (z : Pt) (t S : ℕ) : Prop :=
  ((z.1:ZMod p) - q*(t:ZMod p))*S = q*((z.2:ZMod p) - (t:ZMod p)^2)

def correct (n m : ℕ) (z : Pt) (t : ℕ) : Prop :=
  t < m ↔ toward n z.2 = toward n z.1

lemma slope_cast (p m t S : ℕ) : (slope p m t S : ZMod p) = S := by
  unfold slope
  split <;> simp

lemma slope_bounds (hs : wide p m S) (c : correct n m z t) :
    ((p:ℤ) ≤ 2*(toward n z.2 * toward n z.1 * slope p m t S) ∧
      toward n z.2 * toward n z.1 * slope p m t S ≤ 3*(p:ℤ)) ∧
      |slope p m t S| ≤ 3*(p:ℤ) := by
  unfold wide at hs
  unfold correct toward at c
  unfold slope toward
  rw [abs_le]
  split_ifs at * <;> norm_num at * <;> omega

lemma compatible (h : Good p q m) (e : aligned p q z t S) (i : Label) (hi : i.t = t) :
    ∃ u : ℤ, 0 ≤ u ∧ u < p ∧ ((z.1 - (offset p q m i).1 + u*q:ℤ) : ZMod p) = 0 ∧
      ((z.2 - (offset p q m i).2 + u*slope p m t S:ℤ) : ZMod p) = 0 := by
  letI : Fact p.Prime := ⟨h.prime⟩
  let a := (q*(t:ZMod p)-z.1) / q
  have eq : a*q = q*(t:ZMod p)-z.1 := div_mul_cancel₀ _ h.unit
  have uv : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
  have v : ((offset p q m i).1 : ZMod p) = q * (t:ZMod p) ∧
      ((offset p q m i).2 : ZMod p) = (t:ZMod p)^2 := by
    simp [offset,zoom,para,hi]
  refine ⟨a.val,by positivity,by exact_mod_cast a.val_lt,?_⟩
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,uv,slope_cast,v.1,v.2]
  constructor
  · rw [eq]; ring
  · unfold aligned at e
    apply mul_right_cancel₀ h.unit
    rw [zero_mul,add_mul,mul_right_comm a _ (q:ZMod p),eq]
    linear_combination -e

def gain (p q m t S : ℕ) := Nat.gcd q (slope p m t S).natAbs

lemma shifts_card (h : Good p q m) (f : Frame p n) (hz : z ∈ board n)
    (ht : t < 2*m) (hs : wide p m S) (c : correct n m z t)
    (e : aligned p q z t S) {v : ℕ × ℕ} (hv : v ∈ parallel p q m) :
    p * gain p q m t S ≤ (shifts p q m n S t z v).card := by
  have gp : 0 < gain p q m t S := Nat.gcd_pos_of_pos_left _ h.qpos
  have d1 : (gain p q m t S : ℤ) ∣ (q:ℤ) := by
    exact_mod_cast (show gain p q m t S ∣ q from Nat.gcd_dvd_left _ _)
  have d2 : (gain p q m t S : ℤ) ∣ slope p m t S := by
    have eq : gain p q m t S ∣ (slope p m t S).natAbs := Nat.gcd_dvd_right _ _
    exact Int.natCast_dvd.mpr eq
  have a := slope_bounds hs c
  have b := many_shifts f hz (offset_bounds h (ends ht hs hv).1)
    ⟨by exact_mod_cast h.qlo,by exact_mod_cast h.qhi⟩ a.1 a.2
    (by exact_mod_cast gp : 0 < (gain p q m t S:ℤ)) d1 d2
    (compatible h e (first S t v) rfl)
  simpa only [Int.toNat_natCast,shifts] using b

theorem win_count (h : Good p q m) (f : Frame p n) (hz : z ∈ board n)
    (ht : t < 2*m) (hs : wide p m S) (c : correct n m z t)
    (e : aligned p q z t S) :
    m^2 * (p * gain p q m t S) ≤ (wins p q m n z t).card := by
  have eq : (parallel p q m).card = m^2 := by
    rw [parallel,card_product,card_range,xset_card h,sq]
  calc
    _ = ∑ _v ∈ parallel p q m, p * gain p q m t S := by rw [sum_const,smul_eq_mul,eq]
    _ ≤ ∑ v ∈ parallel p q m, (shifts p q m n S t z v).card :=
      sum_le_sum fun v hv => shifts_card h f hz ht hs c e hv
    _ = ((parallel p q m).biUnion (shifts p q m n S t z)).card :=
      (card_biUnion (parallel_disjoint h ht hs z n)).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr fun _ hv => shift_subset ht hs hv)

end
end MCap
