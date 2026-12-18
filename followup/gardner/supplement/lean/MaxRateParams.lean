import MaxPrimeCount

namespace MCap

/-- The index s gives k = 2^s.  The budget leaves room for smoothing. -/
def scaleBase (s : ℕ) := 200*s^2
def quota (s : ℕ) := (scaleBase s)^(50*s)

lemma quota_ge (s : ℕ) : s ≤ quota s := by
  rcases Nat.eq_zero_or_pos s with rfl|pos
  · exact Nat.zero_le _
  have h : s ≤ scaleBase s := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) s
    unfold scaleBase
    omega
  exact h.trans (Nat.le_self_pow (by omega : 50*s ≠ 0) _)

lemma room_rate {s p D : ℕ} (hs : 8 ≤ s) (d : D ≤ (scaleBase s)^(10*s))
    (pp : quota s ≤ p) :
    2*(2^s)*D ≤ p ∧ 1536*(2*(2^s))^8*(16*D)^4 ≤ p := by
  have sy : 200 ≤ scaleBase s := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) s
    unfold scaleBase
    omega
  have pos : 0 < scaleBase s := by omega
  have k : 2*2^s ≤ (scaleBase s)^(s+1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_left (by omega) _
  constructor
  · exact (Nat.mul_le_mul k d).trans (by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right pos (by omega : s+1+10*s ≤ 50*s)).trans pp)
  · have a : 1536 ≤ (scaleBase s)^2 :=
      (show 1536 ≤ (200:ℕ)^2 by decide).trans (Nat.pow_le_pow_left sy _)
    have b : 16*D ≤ (scaleBase s)^(10*s+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul (by omega) d
    calc
      _ ≤ (scaleBase s)^2 * ((scaleBase s)^(s+1))^8 * ((scaleBase s)^(10*s+1))^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul a (Nat.pow_le_pow_left k 8)) (Nat.pow_le_pow_left b 4)
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
        exact (Nat.pow_le_pow_right pos (by omega : 2+(s+1)*8+(10*s+1)*4 ≤ 50*s)).trans pp

lemma scale_rate {s : ℕ} (hs : 8 ≤ s) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (scaleBase s)^(10*s) ∧ ((2^s:ℕ):ℝ)^5 ≤ R D := by
  obtain ⟨D,dp,d,r⟩ := rich_scale (by omega : 8 ≤ 10*s)
  rw [show 2*(10*s)^2 = scaleBase s by unfold scaleBase; ring] at d
  refine ⟨D,dp,d,le_trans ?_ r⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.mul_comm s 5,pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end MCap
