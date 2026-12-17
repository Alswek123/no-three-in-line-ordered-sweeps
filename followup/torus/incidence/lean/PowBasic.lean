import TorPrimitive
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-! Divisibility notation and elementary congruence facts for prime power tori. -/
namespace TorusPower
open TorusSix Finset

/-- Moduli are integers, exponents and counts are natural numbers. -/
abbrev z (p j : ℕ) : ℤ := (p:ℤ)^j
abbrev box (p j : ℕ) : Finset ℤ := Ico 0 (z p j)
variable {p a k j m : ℕ} {x y u v : ℤ}
lemma pos (hp : p.Prime) (j : ℕ) : 0 < z p j :=
  pow_pos (Int.ofNat_pos.mpr hp.pos) _

lemma prod (p j m : ℕ) : z p (j+m) = z p j * z p m := pow_add _ _ _

lemma z_dvd (p : ℕ) {j m : ℕ} (h : j ≤ m) : z p j ∣ z p m := pow_dvd_pow _ h

lemma z_pos1 (hp : p.Prime) (j : ℕ) : 1 ≤ z p j := pos hp j

lemma z_add1 (p j : ℕ) : z p (j+1) = z p j * p := pow_succ _ _

lemma zsub (p : ℕ) (hj : j ≤ a) : z p j * z p (a-j) = z p a := by
  rw [← prod, Nat.add_sub_of_le hj]

lemma p_dvd (p : ℕ) {j : ℕ} (h : 0 < j) : (p:ℤ) ∣ z p j :=
  dvd_pow_self _ h.ne'

@[simp] lemma count_box (p j : ℕ) : (box p j).card = p^j := by
  simp only [box,z,Int.card_Ico,sub_zero,← Nat.cast_pow,Int.toNat_natCast]

lemma home (hp : p.Prime) (x : ℤ) (j : ℕ) : x % z p j ∈ box p j :=
  mem_Ico.mpr ⟨Int.emod_nonneg _ (pos hp j).ne',Int.emod_lt_of_pos _ (pos hp j)⟩

lemma zmod (n x : ℤ) : x % n ≡ x [ZMOD n] := by
  change x%n%n = x%n
  exact Int.emod_emod _ _

lemma small {x y n : ℤ} (hx : x ∈ Ico 0 n) (hy : y ∈ Ico 0 n)
    (h : x ≡ y [ZMOD n]) : x = y := by
  rw [← Int.emod_eq_of_lt (mem_Ico.mp hx).1 (mem_Ico.mp hx).2,
      ← Int.emod_eq_of_lt (mem_Ico.mp hy).1 (mem_Ico.mp hy).2]
  exact h

lemma absunit (hp : p.Prime) (hx : ¬ (p:ℤ) ∣ x) (m : ℕ) :
    IsCoprime (z p m) x := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hc : Nat.Coprime x.natAbs (p^m) :=
    hp.coprime_pow_of_not_dvd (fun h => hx (Int.natCast_dvd.mpr h))
  simpa only [z,Int.gcd,← Nat.cast_pow,Int.natAbs_ofNat] using hc.symm.gcd_eq_one

lemma invert (hp : p.Prime) (hx : ¬ (p:ℤ) ∣ x) (m : ℕ) (y : ℤ) :
    ∃ t ∈ box p m, t*x ≡ y [ZMOD z p m] := by
  obtain ⟨s,t,h⟩ := absunit hp hx m
  refine ⟨(y*t)%z p m,home hp _ _,?_⟩
  apply ((zmod _ _).mul (Int.ModEq.refl x)).trans
  exact Int.modEq_iff_dvd.mpr ⟨y*s,by linear_combination -y*h⟩

lemma left_dvd {n x y : ℤ} (h : x ≡ y [ZMOD n]) {d : ℤ} (hd : d ∣ n) :
    d ∣ x ↔ d ∣ y := by
  rw [← Int.modEq_zero_iff_dvd,← Int.modEq_zero_iff_dvd]
  exact ⟨fun e => (h.of_dvd hd).symm.trans e,fun e => (h.of_dvd hd).trans e⟩

lemma exact_factor (hj : z p j ∣ x) (hk : ¬ z p (j+1) ∣ x) :
    ∃ u : ℤ, x = z p j*u ∧ ¬ (p:ℤ) ∣ u := by
  obtain ⟨u,rfl⟩ := hj
  refine ⟨u,rfl,?_⟩
  intro hu
  rw [z_add1] at hk
  exact hk (mul_dvd_mul_left _ hu)

lemma split_order (h : ¬ z p a ∣ x) :
    ∃ j < a, z p j ∣ x ∧ ¬ z p (j+1) ∣ x := by
  let F (i : ℕ) : Prop := z p i ∣ x
  let i := Nat.findGreatest F a
  have hi : i ≤ a := Nat.findGreatest_le _
  have he : F i := Nat.findGreatest_spec (Nat.zero_le a) (show F 0 by simp [F,z])
  have ne : i ≠ a := by
    intro e
    rw [e] at he
    exact h he
  have lt : i < a := lt_of_le_of_ne hi ne
  exact ⟨i,lt,he,Nat.findGreatest_is_greatest (Nat.lt_succ_self i) lt⟩

end TorusPower
