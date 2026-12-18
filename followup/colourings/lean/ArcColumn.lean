import ArcBoard
import ArcCubic
import Mathlib.Data.Nat.GCD.Basic

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

noncomputable section

def align (Y a b r s : ℕ) : Prop := a*s+b*Y = a*Y+b*r

lemma sep {Y a b r s t u : ℕ} (ap : 0 < a)
    (f0 : align Y a b r s) (f1 : align Y a b t u)
    (lt : r < t) : a/a.gcd b ≤ t-r := by
  unfold align at *
  have h : b*(t-r) = a*u-a*s := by
    rw [Nat.mul_sub]
    omega
  have v : a ∣ b*(t-r) := by
    rw [h]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have p := Nat.gcd_pos_of_pos_left b ap
  apply Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
  apply (Nat.coprime_div_gcd_div_gcd p).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left p
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),←mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact v

lemma sep_same {Y a b r s t u : ℕ} (ap : 0 < a)
    (f0 : align Y a b r s) (f1 : align Y a b t u)
    (eq : r/(a/a.gcd b) = t/(a/a.gcd b)) : t ≤ r := by
  by_contra! lt
  have h := sep ap f0 f1 lt
  have z := Nat.lt_mul_div_succ t (Nat.div_gcd_pos_of_pos_left b ap)
  rw [←eq,mul_add,mul_one,mul_comm (a/a.gcd b)] at z
  have v := Nat.div_mul_le_self r (a/a.gcd b)
  omega

def choices (n Y a b : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter (fun p => align Y a b p.1.val p.2.val)

lemma choices_iff {n Y a b : ℕ} {p : Fin n × Fin n} :
    p ∈ choices n Y a b ↔ align Y a b p.1.val p.2.val := by
  classical
  simp [choices]

theorem choices_count (n Y b : ℕ) {a : ℕ} (ap : 0 < a) :
    (choices n Y a b).card ≤ n/(a/a.gcd b)+1 := by
  rw [←card_range (n/(a/a.gcd b)+1)]
  apply card_le_card_of_injOn (fun p => p.1.val/(a/a.gcd b))
  · intro p _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right p.1.isLt.le))
  · intro p hp q hq eq
    have x := choices_iff.mp hp
    have y := choices_iff.mp hq
    have he := le_antisymm (sep_same ap y x eq.symm) (sep_same ap x y eq)
    refine Prod.ext (Fin.ext he) (Fin.ext (Nat.eq_of_mul_eq_mul_left ap ?_))
    unfold align at x y
    rw [he] at x
    omega

theorem choices_real (n Y b : ℕ) {a : ℕ} (ap : 0 < a) :
    ((choices n Y a b).card:ℝ) ≤ 1 + (n:ℝ)*(a.gcd b:ℝ)/a := by
  have h := choices_count n Y b ap
  have w : n/(a/a.gcd b)*a ≤ n*a.gcd b := by
    have t := Nat.mul_le_mul_right (a.gcd b) (Nat.div_mul_le_self n (a/a.gcd b))
    rwa [mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at t
  have r : ((n/(a/a.gcd b):ℕ):ℝ) ≤ (n:ℝ)*(a.gcd b:ℝ)/a := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast w
  have z : ((choices n Y a b).card:ℝ) ≤ ((n/(a/a.gcd b):ℕ):ℝ)+1 := by exact_mod_cast h
  linarith

end
end ArcColour
