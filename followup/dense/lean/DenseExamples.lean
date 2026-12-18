import DenseGrowth
import DenseEnergy
import DensePrimes

namespace Dense

open Filter

lemma compare_energy {A C : ℝ} (hc : 0 ≤ C) {k n m r q : ℕ}
    (hk : 0 < k) (hd : n ≤ 260*k) (hm : k ≤ m) (hm' : m ≤ n)
    (he : Real.exp 1 ≤ k) (hl : Real.log n ≤ 264*(r:ℝ)^2)
    (hr : 260*C*(264*(r:ℝ)^2)^⌈A⌉₊ < ((3/2:ℝ)^r - 1)/4)
    (hq : (3/2:ℝ)^r ≤ R q) :
    C * n * (Real.log m)^A < k * (R q - 1) / 4 := by
  have km : (k:ℝ) ≤ m := by exact_mod_cast hm
  have mn : (m:ℝ) ≤ n := by exact_mod_cast hm'
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have mp := kr.trans_le km
  have one := (Real.le_log_iff_exp_le mp).mpr (he.trans km)
  have z : 0 ≤ Real.log m := zero_le_one.trans one
  have term : (Real.log m)^A ≤ (264*(r:ℝ)^2)^⌈A⌉₊ := by
    calc
      _ ≤ (Real.log m)^(⌈A⌉₊:ℝ) := Real.rpow_le_rpow_of_exponent_le one (Nat.le_ceil A)
      _ = (Real.log m)^⌈A⌉₊ := Real.rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ z ((Real.log_le_log mp mn).trans hl) _
  have nd : (n:ℝ) ≤ 260*k := by exact_mod_cast hd
  calc
    _ ≤ C * (260*k) * (264*(r:ℝ)^2)^⌈A⌉₊ :=
      mul_le_mul (mul_le_mul_of_nonneg_left nd hc) term (Real.rpow_nonneg z _) (by positivity)
    _ = k * (260*C*(264*(r:ℝ)^2)^⌈A⌉₊) := by ring
    _ < k * ((R q - 1)/4) :=
      mul_lt_mul_of_pos_left (hr.trans_le (by linarith only [hq])) kr
    _ = _ := by ring

/-- All witnesses are given by the same finite formula. A single witness works for
every choice of logarithm argument between the cardinality and the board side. -/
theorem explicit_examples (A C : ℝ) (hc : 0 ≤ C) (N : ℕ) :
    ∃ P q : ℕ, P.Prime ∧ 0 < q ∧ 4*q < P ∧ P ≤ 8*q ∧
      let S := pts P q
      let n := P^2+q^2
      InBoard n S ∧ Cap S ∧ N ≤ S.card ∧ S.card ≤ n ∧ n ≤ 65*S.card ∧
      ∀ m : ℕ, S.card ≤ m → m ≤ n → C * n * (Real.log m)^A < energy S := by
  obtain ⟨r,hr,hr1,hr2,hr3⟩ := ((growth ⌈A⌉₊ C hc).and
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop N).and
      (eventually_ge_atTop ⌈Real.exp 1⌉₊)))).exists
  obtain ⟨q,hlo,hhi,hg,_⟩ := scales r
  have rq : r < q := Nat.lt_two_pow_self.trans_le hlo
  have hq := Nat.zero_lt_of_lt rq
  obtain ⟨P,hp,h,hu⟩ := board_prime q hq
  obtain ⟨low,mid,high⟩ := size_bounds hp hq h hu
  have rk := rq.trans_le ((Nat.le_self_pow (by decide : 2 ≠ 0) q).trans low)
  have ge : Real.exp 1 ≤ (pts P q).card :=
    (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast (hr3.trans rk.le))
  refine ⟨P,q,hp,hq,h,hu,pts_inBoard hp.pos q,pts_cap hp hq h,hr2.trans rk.le,mid,high,?_⟩
  intro m hm hm'
  exact (compare_energy hc (Nat.zero_lt_of_lt rk) (by omega) hm hm' ge
    ((log_board hr1 hq hhi hu).trans (by nlinarith [sq_nonneg (r:ℝ)]))
    hr hg).trans_le (energy_lower hp hq h)

end Dense
