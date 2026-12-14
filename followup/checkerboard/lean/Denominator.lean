import NormBound
import Sector
import Mathlib.Data.Real.Sqrt

open Board Board.Grid
namespace Prellberg
noncomputable section

variable {u : Profile} {r : Root} {n d : ℕ} {e : ℤ} {w : ℤ × ℤ → ℝ}

/-- The denominator condition is imposed only on the prescribed colour. -/
def multiples (n : ℕ) (e : ℤ) (d : ℕ) (w : ℤ × ℤ → ℝ) :=
  ∀ p ∈ cells n e, ∃ m : ℕ, (m:ℝ)=d*w p

theorem simultaneous (a : u.Exact r) (hn : 1 ≤ n) (he : e=0 ∨ e=1)
    (hw : feasible n e w) (hd : multiples n e d w) :
    ∃ j : ℕ,
    let D := n*alpha r-(∑ p ∈ cells n e, w p)
    let U := D+2*(1/(n:ℝ))
    (-1.7)*(1/(n:ℝ)) ≤ D ∧ |D| ≤ 6*U ∧
      |(j:ℝ)-(d*n:ℕ)*u.gamma| ≤ 300*(d*U) := by
  let v := fun p : Site n e => w p.val
  have hv := (unscaled he w v fun _ => rfl).mp hw
  have eq : (∑ p ∈ cells n e, w p) = (∑ p, v p) := by
    rw [cells_eq n he,← Finset.sum_coe_sort]
  have h (q : Site n e) : ∃ m : ℕ, (m:ℝ)=d*v q :=
    hd q.val (by rw [cells_eq _ he]; exact q.property)
  choose m hm using h
  obtain ⟨f,h₁,h₂,h₃⟩ := stability a hn hv
  refine ⟨∑ p, f p * m p,?_⟩
  rw [eq]
  refine ⟨h₁,h₂,?_⟩
  have matchSum : ((∑ p, f p * m p : ℕ):ℝ) = d * ∑ p, (f p:ℝ)*v p := by
    rw [Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_mul,hm]
    ring
  rw [matchSum,Nat.cast_mul,mul_assoc,← mul_sub,abs_mul,Nat.abs_cast]
  linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) d)]

theorem separation (a : u.Exact r) (hn : 1 ≤ n) (he : e=0 ∨ e=1)
    (hd : 1 ≤ d) (hw : feasible n e w) (hm : multiples n e d w) :
    let U := n*alpha r-(∑ p ∈ cells n e, w p)+2*(1/(n:ℝ))
    0 ≤ U ∧ 1 < 2700^2*(d:ℝ)^3*n*U^2 := by
  have h (p : ℤ × ℤ) : ∃ m : ℕ, (m:ℝ) = if p ∈ cells n e then d*w p else 0 := by
    by_cases hp : p ∈ cells n e
    · rw [if_pos hp]
      exact hm _ hp
    exact ⟨0,by simp [hp]⟩
  choose m h using h
  let k := ∑ p ∈ cells n e, m p
  have sum : (k:ℝ) = d * ∑ p ∈ cells n e, w p := by
    unfold k
    rw [Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [h,if_pos hp]
  obtain ⟨j,_,h₁,h₂⟩ := simultaneous a hn he hw hm
  let D := n*alpha r-(∑ p ∈ cells n e, w p)
  let U := D+2*(1/(n:ℝ))
  change |D| ≤ 6*U at h₁
  have z : |((d*n:ℕ):ℝ)*alpha r-k| ≤ 6*(d*U) := by
    rw [sum,Nat.cast_mul,mul_assoc,← mul_sub,abs_mul,Nat.abs_cast]
    change (d:ℝ)*|D| ≤ _
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) d)]
  have b := Cubic.obstruction a (Nat.mul_pos hd hn) k j (d*U) z h₂
  rw [Nat.cast_mul] at b
  change 0 ≤ U ∧ 1 < 2700^2*(d:ℝ)^3*n*U^2
  exact ⟨by linarith only [h₁,abs_nonneg D],by linarith only [b]⟩

/-- A common denominator for a near-optimal packing obeys n < constant * d³. The error C is absolute mass times n. -/
theorem denominator_bound :
    ∃ z : ℝ, middleRoot z ∧ ∀ (n : ℕ), 1 ≤ n → ∀ e : ℤ, (e=0 ∨ e=1) →
      ∀ d : ℕ, 1 ≤ d → ∀ w, feasible n e w → multiples n e d w →
        ∀ C : ℝ, n*z-C/n ≤ (∑ p ∈ cells n e, w p) →
          (n:ℝ) < 2700^2*d^3*(C+2)^2 := by
  obtain ⟨r⟩ := rootExists
  obtain ⟨u,a⟩ := profileExists r
  refine ⟨alpha r,root_order r,?_⟩
  intro n hn e he d hd w hw hm C hC
  obtain ⟨pos,b⟩ := separation a hn he hd hw hm
  have np : 0 < (n:ℝ) := by positivity
  have upper : n*alpha r-(∑ p ∈ cells n e, w p)+2*(1/(n:ℝ)) ≤ (C+2)/n := by
    rw [add_div]
    linarith only [hC,show 2*(1/(n:ℝ))=2/n by ring]
  have endp := b.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos upper 2) (by positivity))
  rw [div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity)] at endp
  apply lt_of_mul_lt_mul_right _ np.le
  linarith only [endp]

theorem integer_separation (a : u.Exact r) (hn : 1 ≤ n) (he : e=0 ∨ e=1)
    (hw : feasible n e w) (hm : multiples n e 1 w) :
    1/(2700*Real.sqrt n) < n*alpha r-(∑ p ∈ cells n e, w p)+2*(1/(n:ℝ)) := by
  obtain ⟨p,b⟩ := separation a hn he le_rfl hw hm
  simp only [Nat.cast_one,one_pow,mul_one] at b
  have t := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,mul_pow,t]
  linarith only [b]

#print axioms Prellberg.denominator_bound
end
end Prellberg
