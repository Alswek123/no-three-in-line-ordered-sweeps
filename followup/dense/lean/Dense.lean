import DenseBoth

namespace Dense

/-- The two standard normalizations fail on the same arbitrarily large boards. -/
theorem arbitrary_log_power (A C : ℝ) (hc : 0 ≤ C) (N : ℕ) :
    ∃ (n : ℕ) (S : Finset (ℕ × ℕ)), InBoard n S ∧ Cap S ∧
      N ≤ S.card ∧ S.card ≤ n ∧ n ≤ 65*S.card ∧
      C * S.card * (Real.log S.card)^A < energy S ∧
      C * n * (Real.log n)^A < energy S := by
  obtain ⟨P,q,_,_,_,_,hb,hcap,hk,hm,hd,h⟩ := explicit_examples A C hc (N+1)
  refine ⟨_,_,hb,hcap,by omega,hm,hd,?_,h _ hm le_rfl⟩
  have hk1 : (1:ℝ) ≤ (pts P q).card := by exact_mod_cast (by omega : 1 ≤ (pts P q).card)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hc)
    (Real.rpow_nonneg (Real.log_nonneg hk1) A)) (h _ le_rfl hm)

/-- No fixed power of the natural logarithm can bound dense primitive secant energy. -/
theorem no_fixed_log_power (A : ℝ) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
      InBoard n S → Cap S → N ≤ S.card → S.card ≤ n → n ≤ 65*S.card →
      energy S ≤ C * S.card * (Real.log S.card)^A := by
  rintro ⟨C,hc,N,h⟩
  obtain ⟨n,S,hb,ha,hk,hm,hd,hg,_⟩ := arbitrary_log_power A C hc N
  exact not_lt_of_ge (h n S hb ha hk hm hd) hg

theorem no_board_log_power (A : ℝ) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
      InBoard n S → Cap S → N ≤ n → S.card ≤ n → n ≤ 65*S.card →
      energy S ≤ C * n * (Real.log n)^A := by
  rintro ⟨C,hc,N,h⟩
  obtain ⟨n,S,hb,ha,hk,hm,hd,_,hg⟩ := arbitrary_log_power A C hc N
  exact not_lt_of_ge (h n S hb ha (hk.trans hm) hm hd) hg

/-- Conjecture 5.2 fails even under the fixed density condition n ≤ 65k. -/
theorem dense_log_false :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
      InBoard n S → Cap S → N ≤ S.card → S.card ≤ n → n ≤ 65*S.card →
      energy S ≤ C * S.card * Real.log S.card := by
  simpa only [Real.rpow_one] using no_fixed_log_power 1


/-- The normalizations in both assertions of Conjecture 5.2, with the same extra
real logarithmic exponent on the two right-hand sides. -/
theorem normalized_both (A C : ℝ) (hc : 0 ≤ C) (N : ℕ) :
    ∃ (n : ℕ) (S : Finset (ℕ × ℕ)), InBoard n S ∧ Cap S ∧
      N ≤ S.card ∧ S.card ≤ n ∧ n ≤ 65*S.card ∧
      C * ((S.card:ℝ)^2 / n) * (Real.log S.card)^(A+1) < energy S ∧
      ∃ H : ℕ, 1 ≤ H ∧ H ≤ n ∧
        C * ((S.card:ℝ)^2 / n) * H * (Real.log S.card)^A < heightCount S H := by
  obtain ⟨n,S,hb,ha,lo,kn,nk,H,h1,h2,h⟩ :=
    arbitrarily_large_both (A+1) C hc (max N ⌈Real.exp 1⌉₊)
  obtain ⟨he,hh⟩ := h S.card le_rfl kn
  have ge : Real.exp 1 ≤ S.card :=
    (Nat.le_ceil _).trans (by exact_mod_cast (max_le_iff.mp lo).2)
  have kp := (Real.exp_pos 1).trans_le ge
  have ln := (Real.le_log_iff_exp_le kp).mpr ge
  have lk := zero_le_one.trans ln
  have kr : (S.card:ℝ) ≤ n := by exact_mod_cast kn
  have size : (S.card:ℝ)^2 / n ≤ n := by
    rw [div_le_iff₀ (kp.trans_le kr), ← sq]
    exact pow_le_pow_left₀ kp.le kr _
  have coeff := mul_le_mul_of_nonneg_left size hc
  refine ⟨n,S,hb,ha,(max_le_iff.mp lo).1,kn,nk,?_,H,h1,h2,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right coeff (Real.rpow_nonneg lk _)) he
  · exact lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_right coeff (by positivity))
      (Real.rpow_le_rpow_of_exponent_le ln (by linarith only : A ≤ A+1))
      (Real.rpow_nonneg lk A) (by positivity)) hh

theorem no_normalized_height_power (A : ℝ) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
      InBoard n S → Cap S → N ≤ S.card → S.card ≤ n → n ≤ 65*S.card →
      ∀ H : ℕ, 1 ≤ H → H ≤ n →
        heightCount S H ≤ C * ((S.card:ℝ)^2 / n) * H * (Real.log S.card)^A := by
  rintro ⟨C,hc,N,h⟩
  obtain ⟨n,S,hb,ha,hk,kn,nk,_,H,h1,h2,hh⟩ := normalized_both A C hc N
  exact not_lt_of_ge (h n S hb ha hk kn nk H h1 h2) hh

theorem no_normalized_energy_power (A : ℝ) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
      InBoard n S → Cap S → N ≤ S.card → S.card ≤ n → n ≤ 65*S.card →
        energy S ≤ C * ((S.card:ℝ)^2 / n) * (Real.log S.card)^A := by
  rintro ⟨C,hc,N,h⟩
  obtain ⟨n,S,hb,ha,hk,kn,nk,he,_⟩ := normalized_both (A-1) C hc N
  rw [sub_add_cancel] at he
  exact not_lt_of_ge (h n S hb ha hk kn nk) he

/-- The height-count assertion fails with positive integer cutoffs up to n. -/
theorem conjecture52_height_false :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
      InBoard n S → Cap S → N ≤ S.card → S.card ≤ n → n ≤ 65*S.card →
      ∀ H : ℕ, 1 ≤ H → H ≤ n →
        heightCount S H ≤ C * ((S.card:ℝ)^2 / n) * H := by
  simpa only [Real.rpow_zero, mul_one] using no_normalized_height_power 0

/-- The energy assertion fails in the same density regime. -/
theorem conjecture52_energy_false :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
      InBoard n S → Cap S → N ≤ S.card → S.card ≤ n → n ≤ 65*S.card →
        energy S ≤ C * ((S.card:ℝ)^2 / n) * Real.log S.card := by
  simpa only [Real.rpow_one] using no_normalized_energy_power 1

end Dense
