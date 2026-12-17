import BalanceSimplex

namespace Balance
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {ι α : Type} [Fintype ι] [Fintype α]

def price (U : α → ι → ℚ) (b : ι → ℚ) : Prop :=
  ∀ w : ι → ℚ, ∃ a : α, ∑ i, w i * (b i - U a i) ≤ 0

def col (U : α → ι → ℚ) (c : α → ℚ) (i : ι) := ∑ a, c a * U a i

def residual (U : α → ι → ℚ) (b : ι → ℚ) (n : ℕ) (c : α → ℚ) (i : ι) :=
  n*b i - col U c i

theorem residual_energy {u x : ι → ℚ}
    (h : ∑ i, u i*x i ≤ 0) (hx : ∀ i, |x i| ≤ 1) :
    (∑ i, (u i + x i)^2) ≤ ∑ i, (u i)^2 + (Fintype.card ι : ℚ) := by
  have z : (∑ i, x i^2) ≤ (Fintype.card ι : ℚ) := by
    calc
      _ ≤ ∑ _i : ι, (1:ℚ) := by
        apply sum_le_sum
        intro i _
        obtain ⟨l,r⟩ := abs_le.mp (hx i)
        nlinarith
      _ = _ := by simp
  simp_rw [show ∀ i, (u i+x i)^2 = (u i)^2 + 2*(u i*x i) + x i^2 from
    fun i => by ring]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  linarith

/-- One rational price response per step. The sum of squares grows
    at most by the dimension, including on a tie. -/
theorem greedy {U : α → ι → ℚ} {b : ι → ℚ}
    (p : price U b) (hd : ∀ a i, |b i - U a i| ≤ 1) (n : ℕ) :
    ∃ c : α → ℚ, (∀ a, 0 ≤ c a) ∧ (∑ a, c a) = n ∧
      (∑ i, residual U b n c i ^ 2) ≤ (n:ℚ) * Fintype.card ι := by
  classical
  induction n with
  | zero =>
    exact ⟨fun _ => 0,fun _ => le_rfl,by simp,by simp [residual, col]⟩
  | succ n ih =>
    obtain ⟨c,hc,hs,hr⟩ := ih
    obtain ⟨a,ha⟩ := p (residual U b n c)
    let c' := fun t => c t + if t = a then (1:ℚ) else 0
    have r : ∀ i, residual U b (n+1) c' i =
        residual U b n c i + (b i - U a i) := by
      intro i
      have e : col U c' i = col U c i + U a i := by
        simp [col,c',add_mul,sum_add_distrib,ite_mul]
      rw [residual,e,residual,Nat.cast_succ]
      ring
    refine ⟨c',?_,?_,?_⟩
    · intro t
      exact add_nonneg (hc t) (by split <;> norm_num)
    · simp [c',sum_add_distrib,hs]
    · simp_rw [r]
      have t := residual_energy (u := residual U b n c)
        (x := fun i => b i - U a i) ha (hd a)
      rw [Nat.cast_succ]
      linarith

theorem priced_average {U : α → ι → ℚ} {b : ι → ℚ}
    (p : price U b) (hd : ∀ a i, |b i - U a i| ≤ 1) {n : ℕ} {ε : ℚ}
    (hpos : (0:ℚ) < n) (he : 0 < ε)
    (hN : (Fintype.card ι : ℚ) ≤ n*ε^2) :
    ∃ c : α → ℚ, (∀ a, 0 ≤ c a) ∧ (∑ a, c a) = 1 ∧
      ∀ i, |col U c i - b i| ≤ ε := by
  obtain ⟨c,hc,hs,hr⟩ := greedy p hd n
  let d := fun a => c a * (n:ℚ)⁻¹
  refine ⟨d,fun a => mul_nonneg (hc a) (inv_nonneg.mpr hpos.le),?_,?_⟩
  · unfold d
    rw [← sum_mul,hs,mul_inv_cancel₀ hpos.ne']
  intro i
  have u : residual U b n c i ^ 2 ≤ ∑ j, residual U b n c j ^ 2 :=
    single_le_sum (f := fun j => residual U b n c j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)
  have s : residual U b n c i ^ 2 ≤ ((n:ℚ)*ε)^2 :=
    (u.trans hr).trans ((mul_le_mul_of_nonneg_left hN hpos.le).trans_eq (by ring))
  have rel : (col U d i - b i) * n = -residual U b n c i := by
    have e : col U d i * n = col U c i := by
      unfold col d
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      calc
        _ = c a * U a i * ((n:ℚ)⁻¹*n) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hpos.ne',mul_one]
    rw [sub_mul,e,residual]
    ring
  apply le_of_mul_le_mul_right _ hpos
  have h : |col U d i - b i| * n = |residual U b n c i| := by
    rw [← abs_neg (residual U b n c i),← rel,abs_mul,abs_of_pos hpos]
  rw [h]
  have ht := mul_pos hpos he
  rw [abs_le]
  constructor <;> nlinarith

end Balance
