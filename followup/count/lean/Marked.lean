import Average

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]
namespace Family
variable (F : Family V) {A : Finset V} {j : ℕ} {x y : V}


def marked (f : Finset V → V → ℝ) (A : Finset V) : ℝ := ∑ x ∈ A, f A x
def recent (f : Finset V → V → ℝ) (A : Finset V) : ℝ :=
  ∑ x, F.prob A x * f (insert x A) x
def older (f : Finset V → V → ℝ) (A : Finset V) (x : V) : ℝ :=
  ∑ y, F.prob A y * f (insert y A) x

theorem split_mark (f : Finset V → V → ℝ) (A : Finset V) :
    F.step (marked f) A = F.recent f A + marked (F.older f) A := by
  simp only [step, recent, marked]
  simp only [older]
  rw [sum_comm (s := A), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A
  · simp [F.zero hx]
  rw [sum_insert hx, mul_add, mul_sum]

theorem adjacent (f : Finset V → V → ℝ) (A : Finset V) :
    F.recent (F.older f) A = F.step (F.recent f) A := by
  simp only [step, recent, older, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [insert_comm x y]
  exact congrArg (· * f (insert y (insert x A)) y) (F.commute A y x)

theorem symmetry (j : ℕ) (f : Finset V → V → ℝ) :
    F.expect (j+1) (marked f) = ((j:ℝ)+1) * F.expect j (F.recent f) := by
  have e (g : Finset V → V → ℝ) :
      F.step (marked g) = fun A => F.recent g A + marked (F.older g) A :=
    funext (F.split_mark g)
  induction j generalizing f with
  | zero =>
    rw [succ_expect,e,zero_expect,zero_expect]
    simp [marked]
  | succ j ih =>
    rw [succ_expect, e, expect_add, ih, funext (F.adjacent f),
        ← F.succ_expect j (F.recent f)]
    push_cast
    ring

end Family
end Reveal
