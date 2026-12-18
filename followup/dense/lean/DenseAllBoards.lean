import DenseExamples
import DenseFill

namespace Dense

open Filter

/-- For every sufficiently large prescribed board side n, a cap of size
between n/260 and n beats the given power of the logarithm. -/
theorem all_large_boards (A C : ℝ) (hc : 0 ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℕ × ℕ), InBoard n S ∧ Cap S ∧
      S.card ≤ n ∧ n ≤ 260*S.card ∧
      ∀ m : ℕ, S.card ≤ m → m ≤ n → C * n * (Real.log m)^A < energy S := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((growth ⌈A⌉₊ C hc).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop ⌈Real.exp 1⌉₊)))
  refine ⟨budget s,?_⟩
  intro n hn
  obtain ⟨r,sr,lo,up⟩ := last_fit budget budget_ge hn
  obtain ⟨hr,hr1,hr2⟩ := hs r sr
  obtain ⟨Q,Qlo,Qhi,Qg,_⟩ := scales r
  have rQ : r < Q := Nat.lt_two_pow_self.trans_le Qlo
  have fits : 65*Q^2 ≤ n := (Nat.mul_le_mul_left 65 (Nat.pow_le_pow_left Qhi 2)).trans lo
  obtain ⟨q,Qq,rg,qlo,qhi⟩ := fill_multiple (Nat.zero_lt_of_lt rQ) fits
  have hq : 0 < q := (Nat.zero_lt_of_lt rQ).trans_le Qq
  obtain ⟨P,hp,h,hu⟩ := board_prime q hq
  obtain ⟨low,mid,_⟩ := size_bounds hp hq h hu
  have fit : P^2 + q^2 ≤ n := by
    have := Nat.pow_le_pow_left hu 2
    nlinarith only [this,qlo]
  have hd : n ≤ 260*(pts P q).card := qhi.trans (Nat.mul_le_mul_left _ low)
  have rk : r < (pts P q).card :=
    (rQ.trans_le Qq).trans_le ((Nat.le_self_pow (by decide : 2 ≠ 0) q).trans low)
  have ge : Real.exp 1 ≤ (pts P q).card :=
    (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast (hr2.trans rk.le))
  have hb : InBoard n (pts P q) := by
    intro a ha
    obtain ⟨x,y⟩ := pts_inBoard hp.pos q a ha
    exact ⟨x.trans_le fit,y.trans_le fit⟩
  refine ⟨pts P q,hb,pts_cap hp hq h,mid.trans fit,hd,?_⟩
  intro m hm hm'
  have ng : 0 < n := lt_of_lt_of_le (Nat.zero_lt_of_lt rk) (mid.trans fit)
  exact (compare_energy hc (Nat.zero_lt_of_lt rk) hd hm hm' ge (budget_log hr1 ng up)
    hr (Qg.trans rg)).trans_le (energy_lower hp hq h)

end Dense
