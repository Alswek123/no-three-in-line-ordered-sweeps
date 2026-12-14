import LineRisk
import Marked

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A finite list of lines. No two different lines share a pair of points. -/
structure Atlas (V I : Type) where
  J : Finset I
  line : I → Finset V
  shared : ∀ {i j}, i ∈ J → j ∈ J → ∀ {x y}, x ≠ y →
    x ∈ line i → y ∈ line i → x ∈ line j → y ∈ line j → i = j

variable {I : Type}

namespace Atlas
variable (L : Atlas V I) {p : V → ℝ} {q : V → V → ℝ}

structure Weights (w : I → ℝ) (S t W : ℝ) : Prop where
  small : 0 < t
  lower : ∀ i ∈ L.J, 8*t ≤ w i
  upper : ∀ i ∈ L.J, w i ≤ W
  top : 0 ≤ W
  total : ∑ i ∈ L.J, w i ^ 3 ≤ S/2
  pos : 0 < S
  through : ∀ x : V, ∑ i ∈ L.J, (if x ∈ L.line i then w i ^ 2 else 0) = S

def cost (p : V → ℝ) (r : V) := ∑ i ∈ L.J, danger p (L.line i) r

def legal (F : Family V) : Prop :=
  ∀ T ∈ F.sets, ∀ i ∈ L.J, ∀ r ∈ T, ∀ x ∈ T, ∀ y ∈ T,
    r ∈ L.line i → x ∈ L.line i → y ∈ L.line i → r ≠ x → r ≠ y → x ≠ y → False

theorem charge_once (h : PairLaw p q) (r x : V) :
    ∑ i ∈ L.J, charge p q (L.line i) r x ≤ bill p q r x := by
  classical
  by_cases hex : ∃ i ∈ L.J, r ∈ L.line i ∧ x ∈ L.line i ∧ r ≠ x
  · obtain ⟨i,hi,hr,hx,ne⟩ := hex
    rw [sum_eq_single_of_mem i hi]
    · rw [charge,if_pos ⟨hr,hx,ne⟩]
    intro k hk hki
    exact if_neg fun e => hki (L.shared hk hi ne e.1 e.2.1 hr hx)
  · have hz : ∀ i ∈ L.J, charge p q (L.line i) r x = 0 :=
      fun i hi => if_neg fun e => hex ⟨i,hi,e⟩
    rw [sum_eq_zero hz]
    exact h.cost _ _

theorem charges (h : PairLaw p q) :
    ∑ i ∈ L.J, ∑ r, toll p q (L.line i) r ≤ ∑ r, ∑ x, bill p q r x := by
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  simp only [toll]
  rw [sum_comm]
  exact sum_le_sum fun x _ => L.charge_once h r x

variable {w : I → ℝ} {S t W : ℝ}

theorem incidence (hw : L.Weights w S t W) (p : V → ℝ) :
    ∑ i ∈ L.J, w i ^ 2 * lm p t (L.line i) = S * smallMass p t := by
  have h (i : I) : w i ^ 2 * lm p t (L.line i) =
      ∑ x ∈ light p t, (if x ∈ L.line i then w i ^ 2 else 0) * p x := by
    rw [lm,supportOn,inter_comm, ← filter_mem_eq_inter, mul_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  simp_rw [h]
  rw [sum_comm,smallMass,mul_sum]
  exact sum_congr rfl fun x _ => by rw [← sum_mul,hw.through]

theorem lower (hw : L.Weights w S t W) (h : PairLaw p q) :
    S * smallMass p t - S/2 ≤
      2 * (∑ r, p r * L.cost (q r) r) + 12*W * (∑ r, ∑ x, bill p q r x) := by
  have h1 (i : I) (hi : i ∈ L.J) : w i ^ 2 * lm p t (L.line i) - w i ^ 3 ≤
      2 * (∑ r, p r * danger (q r) (L.line i) r) +
        12 * W * (∑ r, toll p q (L.line i) r) := by
    have hu := hw.lower i hi
    refine (one_line h (L.line i) (by linarith [hw.small]) hw.small.le hu).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hw.upper i hi) (by norm_num))
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => charge_nn h _ _ _))
  have hc := sum_le_sum h1
  rw [sum_sub_distrib,L.incidence hw,sum_add_distrib,← mul_sum,← mul_sum,
    sum_comm (s := L.J) (t := univ)] at hc
  have hu := mul_le_mul_of_nonneg_left (L.charges h)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) hw.top)
  simp only [cost, mul_sum]
  simp only [mul_sum] at hc hu
  exact (sub_le_sub le_rfl hw.total).trans (hc.trans (add_le_add le_rfl hu))

end Atlas
end Reveal
