import TwoDraws

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]
namespace Family
variable (F : Family V) {A : Finset V} {j : ℕ} {x y : V}


def expect : ℕ → (Finset V → ℝ) → ℝ
| 0, f => f ∅
| j+1, f => expect j (F.step f)

def avgH (j : ℕ) := F.expect j F.localH
def gap (j : ℕ) := F.avgH j - F.avgH (j+1)

@[simp] theorem zero_expect (f : Finset V → ℝ) : F.expect 0 f = f ∅ := rfl
theorem succ_expect (j : ℕ) (f : Finset V → ℝ) :
    F.expect (j+1) f = F.expect j (F.step f) := rfl

theorem expect_mono {f g : Finset V → ℝ} (j : ℕ)
    (hg : ∀ A, F.Valid A j → f A ≤ g A) :
    F.expect j f ≤ F.expect j g := by
  induction j generalizing f g with
  | zero => exact hg _ F.start
  | succ j ih =>
    rw [succ_expect,succ_expect]
    refine ih fun A ha => sum_le_sum fun x _ => ?_
    rcases (F.nn A x).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hg _ (F.valid_insert ha h)) h.le

theorem expect_eq {f g : Finset V → ℝ} (j : ℕ)
    (h : ∀ A, F.Valid A j → f A = g A) :
    F.expect j f = F.expect j g :=
  (F.expect_mono j fun A ha => (h A ha).le).antisymm
    (F.expect_mono j fun A ha => (h A ha).ge)

theorem expect_const (hj : j ≤ F.m) (c : ℝ) : F.expect j (fun _ => c) = c := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [F.succ_expect]
    refine Eq.trans (F.expect_eq (g := fun _ => c) j fun A ha => ?_) (ih (by omega))
    rw [step, ← sum_mul,F.norm ha hj,one_mul]

theorem expect_add (j : ℕ) (f g : Finset V → ℝ) :
    F.expect j (fun A => f A + g A) = F.expect j f + F.expect j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    rw [succ_expect, succ_expect, succ_expect, ← ih]
    exact F.expect_eq j fun A _ => by simp only [step, mul_add, sum_add_distrib]

theorem expect_sub (j : ℕ) (f g : Finset V → ℝ) :
    F.expect j (fun A => f A - g A) = F.expect j f - F.expect j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    rw [succ_expect, succ_expect, succ_expect, ← ih]
    exact F.expect_eq j fun A _ => by simp only [step, mul_sub, sum_sub_distrib]

theorem expect_scale (j : ℕ) (r : ℝ) (f : Finset V → ℝ) :
    F.expect j (fun A => r * f A) = r * F.expect j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [succ_expect,succ_expect,← ih]
    refine F.expect_eq j fun A _ => ?_
    rw [step,step,mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem expect_diff (j : ℕ) : F.expect j F.diff = F.gap j :=
  F.expect_sub j F.localH (F.step F.localH)

theorem gap_nn (hj : j+1 < F.m) : 0 ≤ F.gap j := by
  have h := F.expect_mono (f := fun _ => 0) (g := F.diff) j fun _ a => F.diff_nn a hj
  rwa [F.expect_const (by omega : j ≤ F.m),F.expect_diff] at h

theorem decreases {i : ℕ} (hij : i ≤ j) (hj : j < F.m) : F.avgH j ≤ F.avgH i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    exact (sub_nonneg.mp (F.gap_nn hj)).trans (ih (by omega))

theorem chain_step (hj : j < F.m) :
    F.avgH j = F.expect j F.logCount + Real.log ((F.m-j : ℕ) : ℝ) -
      F.expect (j+1) F.logCount := by
  have h := F.expect_eq j (f := F.localH)
    (g := fun A => F.logCount A + Real.log ((F.m-j : ℕ) : ℝ) - F.step F.logCount A)
    fun _ ha => F.chain ha hj
  rw [expect_sub,expect_add,F.expect_const hj.le] at h
  exact h

theorem accumulated (hj : j ≤ F.m) :
    ∑ i ∈ range j, F.avgH i = Real.log (F.sets.card : ℝ) -
      F.expect j F.logCount + ∑ i ∈ range j, Real.log ((F.m-i : ℕ) : ℝ) := by
  induction j with
  | zero => simp [logCount, F.begin_count]
  | succ j ih =>
    rw [sum_range_succ,sum_range_succ,ih (by omega),F.chain_step hj]
    ring

theorem all_entropy :
    ∑ i ∈ range F.m, F.avgH i = Real.log (F.sets.card : ℝ) +
        ∑ i ∈ range F.m, Real.log ((F.m-i : ℕ) : ℝ) := by
  have h := F.expect_eq F.m (f := F.logCount) (g := fun _ => 0) fun A ha =>
    show Real.log (F.count A) = 0 by rw [F.finish ha,Real.log_one]
  rw [F.accumulated le_rfl,h,F.expect_const le_rfl,sub_zero]

end Family
end Reveal
