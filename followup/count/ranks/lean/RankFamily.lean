import RankInput
import Blocked

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! An actual finite family in a partial linear space. A pair of
predictions can be blocked by at most one past witness. -/
variable {V I : Type} [Fintype V] [DecidableEq V]
  {L : Atlas V I} {F : Family V} {A : Finset V} {j : ℕ}

def trigger (M : Menu) (p : V → ℝ) (s : Finset V) (r x y : V) : ℝ :=
  if r ∈ s ∧ x ∈ s ∧ y ∈ s ∧ r ≠ x ∧ r ≠ y ∧ x ≠ y then
    p x * M.debit (p y) else 0

def mark (M : Menu) (L : Atlas V I) (F : Family V) (A : Finset V) (r : V) :=
  ∑ i ∈ L.J, ∑ x, ∑ y, trigger M (F.prob A) (L.line i) r x y

def Z (M : Menu) (F : Family V) (A : Finset V) :=
  lifted M.n M.w M.cut (F.prob A)

def absent (q : V → V → ℝ) (x y : V) : ℝ :=
  if q x y = 0 then 1 else 0

omit [Fintype V] in
theorem unique_mark (M : Menu) (hl : L.legal F) (x y : V) :
    (∑ i ∈ L.J, ∑ r ∈ A, trigger M (F.prob A) (L.line i) r x y) ≤
    F.prob A x*(absent (F.nextProb A) x y * M.debit (F.prob A y)) := by
  classical
  rcases (F.nn A x).eq_or_lt with hx | hx
  · simp [trigger,← hx]
  by_cases ex : ∃ i ∈ L.J, ∃ r ∈ A, r ∈ L.line i ∧ x ∈ L.line i ∧ y ∈ L.line i ∧
      r ≠ x ∧ r ≠ y ∧ x ≠ y
  · obtain ⟨i,hi,r,hr,ri,xi,yi,rx,ry,xy⟩ := ex
    rw [sum_eq_single_of_mem i hi]
    · rw [sum_eq_single_of_mem r hr]
      · rw [trigger,if_pos ⟨ri,xi,yi,rx,ry,xy⟩,absent,
          if_pos (hl.reject hi hr ri xi yi rx ry xy),one_mul]
      intro s hs ne
      exact if_neg fun e => ne (hl.only hi hr ri xi hx hs e.1)
    intro k hk ne
    exact sum_eq_zero fun s _ => if_neg fun e =>
      ne (L.shared hk hi xy e.2.1 e.2.2.1 xi yi)
  have hz : ∀ i ∈ L.J, ∑ r ∈ A, trigger M (F.prob A) (L.line i) r x y = 0 :=
    fun i hi => sum_eq_zero fun r hr => if_neg fun e => ex ⟨i,hi,r,hr,e⟩
  rw [sum_eq_zero hz]
  exact mul_nonneg hx.le (mul_nonneg (by unfold absent;split <;> norm_num) (M.paid (F.nn A y)))

theorem rank_drop (M : Menu) (hl : L.legal F)
    (a : F.Valid A j) (hj : j+1 < F.m) :
    Family.marked (mark M L F) A ≤ Z M F A - F.step (Z M F) A := by
  have h := lift_charge (F.law a hj) (fun _ hi => M.weight hi) M.pos
    (absent (F.nextProb A)) (by intro x y; unfold absent;split <;> norm_num)
    (by intro x y u; unfold absent at u;split at u <;> simp_all only [lt_self_iff_false])
  apply le_trans _ h
  simp only [Family.marked,mark,Menu.debit]
  rw [sum_comm (s:=A)]
  have rearr (i : I) :
      ∑ r ∈ A, ∑ x, ∑ y, trigger M (F.prob A) (L.line i) r x y =
      ∑ x, ∑ y, ∑ r ∈ A, trigger M (F.prob A) (L.line i) r x y := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [rearr]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun y _ => unique_mark M hl x y

theorem adaptive_loss (M : Menu) (hl : L.legal F) (hj : j+2 < F.m) :
    ((j:ℝ)+1)*F.expect j (F.recent (mark M L F)) ≤
    F.expect (j+1) (Z M F) - F.expect (j+2) (Z M F) := by
  rw [← F.symmetry,F.succ_expect (j+1),← F.expect_sub]
  exact F.expect_mono (j+1) fun _ a => rank_drop M hl a hj

def curve (F : Family V) (j : ℕ) (c : ℝ) : ℝ :=
  F.expect j (fun A => clipped c (F.prob A))

theorem falling (F : Family V) (hj : j+1 < F.m) (c : ℝ) :
    curve F (j+1) c ≤ curve F j c :=
  F.expect_mono j fun _ a => shrink (F.law a hj) c

end Ranked
end Reveal
