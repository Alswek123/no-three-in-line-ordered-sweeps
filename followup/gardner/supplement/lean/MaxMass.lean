import MaxRich
import MaxPick
import MaxCount

namespace MCap
open Finset
noncomputable section

variable {p q m n D d t : ℕ} {z : Pt} [Fact p.Prime] {ξ ζ : ZMod p}

/-- Pointwise comparison before interchanging the t and divisor sums. -/
theorem cost_label (h : Good p q m) (f : Frame p n) (hz : z ∈ board n)
    (ex : (z.1:ZMod p) = (q:ZMod p)*ξ) (ey : ζ = ξ^2-z.2)
    (ht : t ∈ range (2*m)) :
    (m:ℝ)^2*p * (∑ d ∈ q.divisors, if t ∈ marks n m z ξ ζ d then (d.totient:ℝ) else 0)
      ≤ (wins p q m n z t).card := by
  classical
  by_cases hu : usable n m z ξ ζ t
  · have a := win_count h f hz (mem_range.mp ht) hu.2.2 hu.1 (rise_aligned ex ey hu.2.1)
    have e : (m:ℝ)^2*p*(gain p q m t (rise ξ ζ t):ℝ) ≤ (wins p q m n z t).card := by
      rw [mul_assoc]
      exact_mod_cast a
    rw [gain,gcd_totient_sum h.qpos] at e
    simpa only [marks,mem_filter,ht,hu,true_and] using e
  · simp [marks,hu]

theorem cost_divisor (n : ℕ) (z : Pt) (hξ : interior m ξ) (ζ : ZMod p)
    (thin : 100*m ≤ p) (hd : 0 < d) (dm : 2*d ≤ m)
    (big : 1536*p^7*(16*d)^4 ≤ m^8) :
    (m:ℝ)^4 * ((d.totient:ℝ)/d) ≤
      64 * ((m:ℝ)^2*p * (∑ t ∈ range (2*m),
        if t ∈ marks n m z ξ ζ d then (d.totient:ℝ) else 0)) := by
  have e : (m:ℝ)^2 ≤ 64*(p:ℝ)*d*(marks n m z ξ ζ d).card := by
    exact_mod_cast mark_count n z hξ ζ thin hd dm big
  have sub : (range (2*m)).filter (fun t => t ∈ marks n m z ξ ζ d) =
      marks n m z ξ ζ d := by ext; simp [marks]
  rw [← sum_filter,sub,sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (le_of_eq (by ring : (m:ℝ)^4*d.totient = (m:ℝ)^2*((m:ℝ)^2*d.totient))).trans
    ((mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (m:ℝ)^2*d.totient)).trans
      (le_of_eq (by ring)))

theorem mass (h : Good p q m) (f : Frame p n) (hz : z ∈ board n)
    (ex : (z.1:ZMod p) = (q:ZMod p)*ξ) (hξ : interior m ξ)
    (div : D ∣ q) (dm : 2*D ≤ m) (big : 1536*p^7*(16*D)^4 ≤ m^8) :
    (m:ℝ)^4 * R D ≤ 64 * ∑ t ∈ range (2*m), ((wins p q m n z t).card:ℝ) := by
  let ζ := ξ^2-(z.2:ZMod p)
  let w (t d : ℕ) := if t ∈ marks n m z ξ ζ d then (d.totient:ℝ) else 0
  have sub : D.divisors ⊆ q.divisors := fun i hi =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hi).1.trans div,h.qpos.ne'⟩
  unfold R
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ D.divisors, 64 * ((m:ℝ)^2*p * (∑ t ∈ range (2*m), w t d)) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨dvd,ne⟩ := Nat.mem_divisors.mp hd
      have dp := Nat.pos_of_dvd_of_pos dvd (Nat.pos_of_ne_zero ne)
      have b := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) dvd
      exact cost_divisor n z hξ ζ h.thin dp (by omega)
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 b) 4)).trans big)
    _ = 64 * ∑ t ∈ range (2*m), ((m:ℝ)^2*p * ∑ d ∈ D.divisors, w t d) := by
      rw [← mul_sum,← mul_sum,sum_comm,← mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro t ht
      refine le_trans ?_ (cost_label (ζ:=ζ) h f hz ex rfl ht)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg sub (by intros; unfold w; split <;> positivity)

end
end MCap
