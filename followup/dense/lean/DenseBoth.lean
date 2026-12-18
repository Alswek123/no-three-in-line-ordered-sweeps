import DenseAbel
import DenseAllBoards

namespace Dense

/-- Spend one extra logarithm in the energy bound. The height is chosen
before the logarithm argument m, including when the real exponent is negative. -/
theorem joint_transfer {A C : ℝ} {n : ℕ} {S : Finset (ℕ × ℕ)}
    (hc : 0 ≤ C) (hb : InBoard n S) (hk : Real.exp 1 ≤ S.card) (hkn : S.card ≤ n)
    (he : 2*C*n*(Real.log n)^((⌈A⌉₊:ℝ)+1) < energy S) :
    ∃ H : ℕ, 1 ≤ H ∧ H ≤ n ∧ ∀ m : ℕ, S.card ≤ m → m ≤ n →
      C*n*(Real.log m)^A < energy S ∧
      C*n*H*(Real.log m)^A < heightCount S H := by
  have kn : (S.card:ℝ) ≤ n := by exact_mod_cast hkn
  have nz := (Real.exp_pos 1).trans_le (hk.trans kn)
  have ln := (Real.le_log_iff_exp_le nz).mpr (hk.trans kn)
  have lz : (0:ℝ) < Real.log n := zero_lt_one.trans_le ln
  let D : ℝ := C*n*(Real.log n)^⌈A⌉₊
  have hd : 0 ≤ D := by unfold D; positivity
  have high : D * (1 + Real.log n) < energy S := by
    apply lt_of_le_of_lt _ he
    rw [Real.rpow_add_one lz.ne', Real.rpow_natCast]
    calc
      _ ≤ D * (2 * Real.log n) := mul_le_mul_of_nonneg_left (by linarith only [ln]) hd
      _ = _ := by unfold D; ring
  obtain ⟨H,h1,h2,hh⟩ := exists_height hb (by exact_mod_cast nz) hd high
  refine ⟨H,h1,h2,?_⟩
  intro m hm hm'
  have em : Real.exp 1 ≤ m := hk.trans (by exact_mod_cast hm)
  have mp := (Real.exp_pos 1).trans_le em
  have lm := (Real.le_log_iff_exp_le mp).mpr em
  have le : C*n*(Real.log m)^A ≤ D := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (Real.log m)^(⌈A⌉₊:ℝ) := Real.rpow_le_rpow_of_exponent_le lm (Nat.le_ceil A)
      _ = (Real.log m)^⌈A⌉₊ := Real.rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans lm)
        (Real.log_le_log mp (by exact_mod_cast hm')) _
  constructor
  · exact lt_of_le_of_lt (le.trans (le_mul_of_one_le_right hd (by linarith only [lz]))) high
  · rw [mul_right_comm (C*n) (H:ℝ)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (by positivity)) hh

/-- A single cap and a single height on every sufficiently large board. -/
theorem all_large_boards_both (A C : ℝ) (hc : 0 ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℕ × ℕ), InBoard n S ∧ Cap S ∧
      S.card ≤ n ∧ n ≤ 260*S.card ∧
      ∃ H : ℕ, 1 ≤ H ∧ H ≤ n ∧ ∀ m : ℕ, S.card ≤ m → m ≤ n →
        C*n*(Real.log m)^A < energy S ∧
        C*n*H*(Real.log m)^A < heightCount S H := by
  obtain ⟨N,h⟩ := all_large_boards ((⌈A⌉₊:ℝ)+1) (2*C) (by positivity)
  refine ⟨max N (260*⌈Real.exp 1⌉₊), ?_⟩
  intro n hn
  obtain ⟨S,hb,hcap,kn,nk,he⟩ := h n (by omega)
  have ge : Real.exp 1 ≤ S.card := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈Real.exp 1⌉₊ ≤ S.card by omega))
  exact ⟨S,hb,hcap,kn,nk,joint_transfer hc hb ge kn (he n kn le_rfl)⟩

/-- The smaller density constant 65 also works on arbitrarily large boards. -/
theorem arbitrarily_large_both (A C : ℝ) (hc : 0 ≤ C) (N : ℕ) :
    ∃ (n : ℕ) (S : Finset (ℕ × ℕ)), InBoard n S ∧ Cap S ∧
      N ≤ S.card ∧ S.card ≤ n ∧ n ≤ 65*S.card ∧
      ∃ H : ℕ, 1 ≤ H ∧ H ≤ n ∧ ∀ m : ℕ, S.card ≤ m → m ≤ n →
        C*n*(Real.log m)^A < energy S ∧
        C*n*H*(Real.log m)^A < heightCount S H := by
  obtain ⟨P,q,_,_,_,_,hb,ha,lo,kn,nk,he⟩ := explicit_examples ((⌈A⌉₊:ℝ)+1) (2*C)
    (by positivity) (max N ⌈Real.exp 1⌉₊)
  have ge : Real.exp 1 ≤ (pts P q).card :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((max_le_iff.mp lo).2))
  exact ⟨_,_,hb,ha,(max_le_iff.mp lo).1,kn,nk,joint_transfer hc hb ge kn (he _ kn le_rfl)⟩

end Dense
