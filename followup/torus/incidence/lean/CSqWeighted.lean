import CSqEnergy
/-! Combining congruence classes with a direction family. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

lemma weighted (A : Bundle h) (T : Pairs) (u : Pair → ℝ) (hu : ∀ e, 0 ≤ u e) :
    (∑ i ∈ A.rows, A.coeff i * ∑ e ∈ agreeSet T (A.rad i), u e)
    ≤ ∑ e ∈ T, A.F.w e.1 e.2 * u e := by
  simp only [agreeSet,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (A.lower e.1 e.2) (hu e))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun i _ => by split <;> simp)

def Bundle.applyTo (A : Bundle h) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ A.rows, A.coeff i * v (A.rad i)

lemma Bundle.multiply (A : Bundle h) (v w : ℕ → ℝ) (s t : ℝ) :
    A.applyTo (fun d => s*v d + t*w d) = s*A.applyTo v + t*A.applyTo w := by
  unfold applyTo
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma Bundle.overlap (A : Bundle h) (nh : 0 < h) (v : ℕ → ℝ) {N L t : ℝ}
    (hN : 0 ≤ N) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (hv : ∀ d : ℕ, 0 < d → d ∣ h → (N / d)^2 ≤ v d + (N / d)*t)
    (hw : A.applyTo v ≤ A.F.dirs.card * L * N) :
    N ≤ h*L + h.divisors.card*t := by
  rcases hN.eq_or_lt with he|hp
  · rw [← he]; positivity
  have hd : (h:ℝ) ≤ A.F.dirs.card := by exact_mod_cast A.many
  have hc : (A.rows.card:ℝ) ≤ h.divisors.card := by exact_mod_cast A.count
  have ub : (∑ i ∈ A.rows, A.coeff i * (N/(A.rad i:ℝ))^2) ≤
      A.applyTo v + A.rows.card * (N*t) := by
    unfold applyTo
    rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    refine le_trans (mul_le_mul_of_nonneg_left (hv _ (A.pos i hi) (A.div i hi))
      (A.nonneg i hi)) ?_
    rw [mul_add]
    apply add_le_add le_rfl
    refine le_trans (mul_le_mul_of_nonneg_right (A.le i hi) (by positivity)) ?_
    have ne : (A.rad i:ℝ) ≠ 0 := by exact_mod_cast (A.pos i hi).ne'
    rw [← mul_assoc,mul_div_cancel₀ _ ne]
  have hn : (0:ℝ) < h := by exact_mod_cast nh
  have hb := mul_le_mul_of_nonneg_left ub hn.le
  have id : (A.F.dirs.card:ℝ)*N^2 =
      h * ∑ i ∈ A.rows, A.coeff i * (N/(A.rad i:ℝ))^2 := by
    rw [A.mass,mul_assoc,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [div_pow]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < (A.F.dirs.card:ℝ)*N from mul_pos (hn.trans_le hd) hp)
  calc
    _ = A.F.dirs.card*N^2 := by ring
    _ ≤ _ := id.le.trans hb
    _ ≤ (h:ℝ) * (A.F.dirs.card*L*N) +
         A.F.dirs.card * (h.divisors.card * (N*t)) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hw hn.le)
        (mul_le_mul hd (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
          (Nat.cast_nonneg _))
    _ = _ := by ring

lemma estimate {x H v T : ℝ} (hn : 0 ≤ v)
    (ht : 0 ≤ T) (hx : 0 ≤ x) (hu : x^2 ≤ v + H) (hb : H ≤ T^2) :
    x^2 ≤ v + x*T := by
  rcases le_total T x with h|h
  · exact hu.trans (add_le_add le_rfl (hb.trans (by nlinarith)))
  · nlinarith

end
end TorusCount
