import BalanceTrial
import BalancePrice

namespace Balance
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000


variable {ι : Type} [Fintype ι]

/-- Three independent ledgers hold upper bounds for a marked square,
    the opposite of the marked first moment, and the mark. -/
def centered (r hi lo mark : ℚ) := hi - 2*r*lo + r^2*mark

theorem center_step {r p a b c a₀ a₁ b₀ b₁ c₀ c₁ : ℚ} (hr : 0 ≤ r)
    (ha : avg p a₀ a₁ ≤ a) (hb : b ≤ avg p b₀ b₁) (hc : avg p c₀ c₁ = c) :
    avg p (centered r a₀ b₀ c₀) (centered r a₁ b₁ c₁) ≤ centered r a b c := by
  have d := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*r by linarith)
  have e := congrArg (fun x : ℚ => r^2*x) hc
  change r^2*avg p c₀ c₁ = r^2*c at e
  unfold centered avg at *
  linarith only [ha,d,e]

theorem center_terminal {r a b c x : ℚ}
    (hr : 0 ≤ r) (h : c*x^2 ≤ a) (h' : b ≤ c*x) :
    c*(x-r)^2 ≤ centered r a b c := by
  unfold centered
  linarith [mul_le_mul_of_nonneg_left h' hr]

theorem center_start {r a e : ℚ} (h : a ≤ r^2+e) : centered r a r 1 ≤ e := by
  unfold centered
  linarith

theorem cross_identity (a x : ι → ℚ) (z : ℚ) :
    z*(∑ i, a i*x i)^2 =
      ∑ i, ∑ j, a i*a j*(z*x i*x j) := by
  rw [sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem square_cover {a x : ι → ℚ} {z : ℚ} {B : ι → ι → ℚ}
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i j, z*x i*x j ≤ B i j) :
    z*(∑ i, a i*x i)^2 ≤ ∑ i, ∑ j, a i*a j*B i j := by
  rw [cross_identity]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (ha i) (ha j))

theorem square_trigger {c q y : ℚ} (hc : 0 ≤ c) (hq : 0 < q) (hy : q ≤ y) :
    c ≤ c*y^2/q^2 := by
  exact (le_div_iff₀ (pow_pos hq _)).mpr (mul_le_mul_of_nonneg_left (by nlinarith) hc)

/-- If the trial is cancelled, the frozen weight itself is lost.
    With a trial there is only the downward rounding error. -/
theorem lost {a z p x B d : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (h : a*z ≤ p+d ∨ (p = 0 ∧ z ≤ B)) :
    a-x ≤ a*(1-z)+(p-x)+a*B+d := by
  rcases h with h|⟨rfl,h⟩
  · linarith [mul_nonneg ha hb]
  · linarith [mul_le_mul_of_nonneg_left h ha]

theorem high_cover {a w p x b z : ℚ} (hp : 0 ≤ p)
    (hz : 0 ≤ b*z)
    (h : x = 0 ∨ (x ≤ a*w ∧ p ≤ b*z) ∨ p = 0)
    (hw : 0 ≤ a*w) :
    x*p ≤ a*w*(b*z) := by
    rcases h with rfl|⟨he,hf⟩|rfl
    · rw [zero_mul]
      exact mul_nonneg hw hz
    · exact mul_le_mul he hf hp hw
    · rw [mul_zero]
      exact mul_nonneg hw hz

end Balance
