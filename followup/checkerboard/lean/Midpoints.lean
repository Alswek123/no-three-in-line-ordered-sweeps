import Curvature
import GridUpper

open MeasureTheory intervalIntegral
namespace Board
noncomputable section

theorem Profile.target_lower (u : Profile) (h : 0.795 ≤ u.l ∧ u.l ≤ 0.796) : 0.79 ≤ u.target := by
  have a : 0.33 ≤ u.c-u.p := by unfold Profile.c; linarith [u.bp.2,u.bh.2]
  have b : 0.835 ≤ 2*u.l-u.c-u.p := by
    unfold Profile.c
    linarith [h.1,u.bp.2,u.bh.1]
  have d : 0.583 ≤ u.l-u.p := by linarith [h.1,u.bp.2]
  have s : (u.g-u.l)^2 ≤ 0.072^2 := by
    rw [← neg_sq,neg_sub]
    exact pow_le_pow_left₀ (by linarith [u.bg.2,h.1])
      (by linarith [h.2,u.bg.1]) 2
  have C := mul_le_mul a b (by norm_num) (by linarith)
  have D := mul_le_mul u.bh.1 d (by norm_num) (by linarith [u.bh.1])
  have E := pow_le_pow_left₀ (by norm_num) d 2
  unfold Profile.target Profile.lineQ Profile.rawQ Profile.base
  linarith only [C,D,E,s,sq_nonneg u.h]

namespace Grid

def MidBound (P : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ x y, 2*P x ≤ P (x+y)+P (x-y)+2*c*y^2

theorem p_bound (u : Profile) :
    MidBound (expandFee fun t => u.priceP t/u.target) (1/u.target) := by
  intro x y
  unfold expandFee
  field_simp [u.posTarget]
  exact div_le_div_of_nonneg_right (u.p_mid x y) u.posTarget.le

theorem q_bound (u : Profile) :
    MidBound (expandFee fun t => u.priceQ t/u.target) 0 := by
  intro x y
  unfold expandFee
  field_simp [u.posTarget]
  exact div_le_div_of_nonneg_right (u.q_mid x y) u.posTarget.le

theorem near_mean {P : ℝ → ℝ} (hp : ValidPrice P) {c : ℝ} (hb : MidBound P c)
    (s x : ℝ) :
    P (x/s) ≤ mean (cut P s) x + c/(12*s^2) := by
  let F := cut P s
  have hc : Continuous F := cut_cont hp s
  have hi (f : ℝ → ℝ) (hf : Continuous f) := hf.intervalIntegrable (μ:=volume)
    (-(1/2):ℝ) (1/2)
  have q : avg (fun t : ℝ => (2*c/s^2)*t^2) = 2*c/s^2*(1/12) := by
    unfold avg
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
  have h : 2*P (x/s) ≤ avg (fun t => (F (x+t) + F (x+ -t))+(2*c/s^2)*t^2) := by
    refine avg_lower (hi _ (by fun_prop)) ?_
    intro t _
    have z := hb (x/s) (t/s)
    rw [← add_div,← sub_div,div_pow,← mul_div_assoc,mul_comm (2*c) (t^2)] at z
    change _ ≤ (max 0 (P ((x+t)/s))+max 0 (P ((x+ -t)/s)))+_
    rw [← sub_eq_add_neg]
    have u := le_max_right 0 (P ((x+t)/s))
    have v := le_max_right 0 (P ((x-t)/s))
    rw [show 2*c/s^2*t^2=t^2*(2*c)/s^2 by ring]
    exact z.trans (add_le_add (add_le_add u v) le_rfl)
  rw [avg_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    avg_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),q,
    avg_flip (fun t => F (x+t))] at h
  change _ ≤ avg (fun t => F (x+t)) + c/(12*s^2)
  rw [show c/(12*s^2) = c/s^2*(1/12) by ring]
  rw [mul_div_assoc] at h
  linarith only [h]

theorem card_interval (b : ℝ) (S : Finset ℤ) (s : ℝ) (hs : 0 < s)
    (inside : ∀ i ∈ S, -s ≤ (i:ℝ)+b-1/2 ∧ (i:ℝ)+b+1/2 ≤ s) :
    (S.card:ℝ) ≤ 2*s := by
  have h := cost_once (F:=fun _ => (1:ℝ)) continuous_const (fun _ => zero_le_one)
    b S (by linarith : -s ≤ s) inside
  simp only [mean,avg_const,Finset.sum_const,nsmul_eq_mul,mul_one,intervalIntegral.integral_const,smul_eq_mul] at h
  linarith only [h]

theorem sample_cost {P : ℝ → ℝ} (hp : ValidPrice P)
    {c : ℝ} (hb : MidBound P c) (hc : 0 ≤ c)
    (b : ℝ) (S : Finset ℤ) {s : ℝ} (hs : 0 < s)
    (inside : ∀ i ∈ S, -s ≤ (i:ℝ)+b-1/2 ∧ (i:ℝ)+b+1/2 ≤ s) :
    (∑ i ∈ S, P ((i+b)/s)) ≤ s*toll P+c/(6*s) := by
  have int := cost_once (cut_cont hp s) (cut_nn P s) b S (by linarith : -s ≤ s) inside
  rw [cut_cost hp hs] at int
  have y := Finset.sum_le_sum (s:=S) fun (i : ℤ) _ => near_mean hp hb s (i+b)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at y
  refine le_trans y (add_le_add int ?_)
  refine le_trans (mul_le_mul_of_nonneg_right (card_interval b S s hs inside)
    (show 0 ≤ c/(12*s^2) by positivity)) ?_
  exact le_of_eq (by field_simp; ring)

end Grid
end
end Board
