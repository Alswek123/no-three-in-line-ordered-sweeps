import RankLift
import RankCycle

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! A rank menu. Cuts run upwards to the cap at surprise zero.
The weights entered here are the cube roots of the actual charges. -/
structure Menu where
  n : ℕ
  a : ℕ → ℝ
  cut : ℕ → ℝ
  tail : a n = 0
  nn : ∀ i, i ≤ n → 0 ≤ a i
  down : ∀ i, i < n → a (i+1) ≤ a i
  start : cut 0 = 0
  up : ∀ i, i < n → cut i ≤ cut (i+1)
  pos : ∀ i, i < n → 0 < cut (i+1)

namespace Menu
variable (M : Menu)

def w (i : ℕ) := M.a i ^ 3
def b (p : ℝ) := atom M.n M.a M.cut p
def debit (p : ℝ) := atom M.n M.w M.cut p
def rate (p : ℝ) := M.b p / p

theorem weight {i : ℕ} (hi : i < M.n) : M.w (i+1) ≤ M.w i :=
  pow_le_pow_left₀ (M.nn _ hi) (M.down i hi) 3

theorem nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ M.b p :=
  stack_pos (u:=fun i => min p (M.cut i)) M.down fun i hi => le_min hp (M.pos i hi).le

theorem paid {p : ℝ} (hp : 0 ≤ p) : 0 ≤ M.debit p :=
  stack_pos (u:=fun i => min p (M.cut i)) (fun _ hi => M.weight hi) fun i hi => le_min hp (M.pos i hi).le

theorem grows {p q k : ℝ} (hl : 0 ≤ k) (hu : k ≤ 1)
    (h : k*p ≤ q) : k*M.debit p ≤ M.debit q :=
  gate_grow (fun _ hi => M.weight hi) (fun i hi => (M.pos i hi).le) hl hu h

theorem split {p : ℝ} (hp : 0 ≤ p) : M.b p = p*M.rate p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h,zero_mul]
    unfold b atom stack
    apply sum_eq_zero
    intro i hi
    dsimp only
    rw [min_eq_left (M.pos i (mem_range.mp hi)).le, mul_zero]
  · unfold rate
    field_simp

theorem use_cube {p : ℝ} (hp : 0 ≤ p) (he : p ≤ M.cut M.n) :
    p*M.rate p^3 ≤ M.debit p := by
  let u := fun i => min p (M.cut i)
  have hz : u 0 = 0 := by simp [u, M.start, min_eq_right hp]
  have hm : ∀ i, i < M.n → u i ≤ u (i+1) :=
    fun i hi => min_le_min le_rfl (M.up i hi)
  have ha := fun i (hi : i < M.n) => M.nn i hi.le
  have hh : 0 ≤ M.rate p := div_nonneg (M.nonneg hp) hp
  have endp : u M.n = p := min_eq_left he
  have eq : stack M.n M.a u = u M.n*M.rate p := by
    rw [endp]
    exact M.split hp
  have e := stack_cube M.tail hz ha hm hh eq
  rw [endp] at e
  exact e
end Menu

end Ranked
end Reveal
