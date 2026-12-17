import PlaneBin
import PlaneArc

noncomputable section
open Finset
open scoped Classical Real
namespace PlaneSweep
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

open MeasureTheory
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {w : ι → ℝ} {a b : ι → ℝ} {j z : ℝ} {f : ℝ → ℝ}

def envelope (w a b : ι → ℝ) (j z : ℝ) :=
  ∑ i, w i * lerp z (j*a i) ((j+1)*b i)

theorem restore_all (hj : 0 < j) (hz : 0 ≤ z) (w a b : ι → ℝ) :
    envelope w a b j z / (j+z) = ∑ i, w i * chord (a i) (b i) j z := by
  unfold envelope
  rw [Finset.sum_div]
  exact sum_congr rfl fun i _ => by rw [mul_div_assoc,restore hj hz]

theorem pointwise (h : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hj : 0 < j) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hn : 0 ≤ f z) (he : (j+z)*f z ≤ envelope w a b j z) :
    (f z)^2 ≤ ∑ i, w i * quad (a i) (b i) j z := by
  have e : f z ≤ ∑ i, w i * chord (a i) (b i) j z := by
    rw [← restore_all hj hz, le_div_iff₀ (add_pos_of_pos_of_nonneg hj hz),mul_comm]
    exact he
  apply (pow_le_pow_left₀ hn e 2).trans
  refine (square_sum h hw _).trans ?_
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (bin_upper (ha i) (hb i) hj hz hz1) (h i)

theorem weighted_bin (h : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hj : 0 < j) (hi : IntervalIntegrable (fun z => f z ^ 2) volume 0 1)
    (he : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ f z ∧ (j+z)*f z ≤ envelope w a b j z) :
    (∫ z in (0:ℝ)..1, f z^2) ≤ ∑ i, w i*score (a i) (b i) j := by
  let q (i : ι) (z : ℝ) := w i * quad (a i) (b i) j z
  have iq (i : ι) (_ : i ∈ univ) : IntervalIntegrable (q i) volume 0 1 :=
    ((quad_cont _ _ _).intervalIntegrable _ _).const_mul _
  have ig : IntervalIntegrable (fun z => ∑ i, q i z) volume 0 1 := by
    have eq : (fun z => ∑ i, q i z) = ∑ i, q i := by
      funext z
      rw [Finset.sum_apply]
    rw [eq]
    exact IntervalIntegrable.sum univ iq
  refine (intervalIntegral.integral_mono_on zero_le_one hi ig (fun z hz =>
    pointwise h hw ha hb hj hz.1 hz.2 (he z hz).1 (he z hz).2)).trans_eq ?_
  rw [intervalIntegral.integral_finset_sum iq]
  exact sum_congr rfl fun i _ => by
    unfold q
    rw [intervalIntegral.integral_const_mul,quad_integral]

/-- A whole bin has a common fallback bound, or an interpolated envelope. -/
def Certified (w : ι → ℝ) (f : ℝ → ℝ) (s : ι → ℝ) : Prop :=
  (∃ M : ℝ, (∀ z ∈ Set.Icc (0:ℝ) 1, f z^2 ≤ M) ∧ ∀ i, M ≤ s i) ∨
  (∃ (j : ℝ) (a b : ι → ℝ), 0 < j ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
    (∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ f z ∧ (j+z)*f z ≤ envelope w a b j z) ∧
    ∀ i, score (a i) (b i) j ≤ s i)

theorem certified_bin (h : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hi : IntervalIntegrable (fun z => f z ^ 2) volume 0 1)
    {s : ι → ℝ} (e : Certified w f s) :
    (∫ z in (0:ℝ)..1, f z^2) ≤ ∑ i, w i*s i := by
  rcases e with ⟨M,he,hs⟩|⟨j,a,b,hj,ha,hb,he,hs⟩
  · have k : (∫ z in (0:ℝ)..1, f z^2) ≤ M := by
      simpa using intervalIntegral.integral_mono_on zero_le_one hi
        (intervalIntegrable_const (c:=M)) he
    have l := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hs i) (h i)
    rw [← sum_mul,hw,one_mul] at l
    exact k.trans l
  exact (weighted_bin h hw ha hb hj hi he).trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (h i))

theorem pivot_bound (h : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (g : κ → ℝ → ℝ) (s : κ → ι → ℝ) (M : ℝ)
    (hi : ∀ k, IntervalIntegrable (fun z => g k z ^ 2) volume 0 1)
    (he : ∀ k, Certified w (g k) (s k))
    (hs : ∀ i, ∑ k, s k i ≤ M) :
    (∑ k, ∫ z in (0:ℝ)..1, g k z ^ 2) ≤ M := by
  have l := sum_le_sum (s:=univ) fun k _ => certified_bin h hw (hi k) (he k)
  rw [sum_comm (f:=fun k i => w i*s k i)] at l
  simp_rw [← Finset.mul_sum] at l
  exact l.trans (mass_bound h hw _ M hs)

end PlaneSweep
