import RankCombine
import RankFlow

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! A finite count bound for the actual uniform set family. -/
variable {V I : Type} [Fintype V] [DecidableEq V] {F : Family V}
  {L : Atlas V I}

omit [DecidableEq V] in
theorem entropy_cap {p : V → ℝ} (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) {c : ℝ} (hc : 0 < c) :
    entropy p + Real.log c ≤ potential c p := by
  have e : Real.log c = ∑ x, p x * Real.log c := by
    rw [← sum_mul, ht, one_mul]
  unfold entropy potential
  rw [e,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  unfold cap capSlope
  have h := mul_le_mul_of_nonneg_left
    (le_max_left (Real.log c-Real.log (p x)) (0:ℝ)) (hp x)
  linarith only [h,le_min (hp x) hc.le]

def first (F : Family V) (c : ℝ) (j : ℕ) :=
  F.expect j (fun A => potential c (F.prob A))

theorem begin_count (F : Family V) {c : ℝ} (hc : 0 < c) :
    Real.log (F.sets.card : ℝ) + ∑ i ∈ range F.m, Real.log ((F.m-i : ℕ) : ℝ)
      + F.m*Real.log c ≤ ∑ i ∈ range F.m, first F c i := by
  have h : ∑ i ∈ range F.m, (F.avgH i + Real.log c) ≤
      ∑ i ∈ range F.m, first F c i := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have a := F.expect_mono (f:=fun A => F.localH A + Real.log c)
      (g:=fun A => potential c (F.prob A)) i fun A ha =>
      entropy_cap (F.nn A) (F.norm ha hi') hc
    rw [F.expect_add,F.expect_const hi'.le] at a
    exact a
  simpa only [sum_add_distrib,F.all_entropy,sum_const,card_range,nsmul_eq_mul] using h

/-- A menu and proof data for one step of revelation. The field
bound guarantees that each accepted pair transfers in both roles. -/
structure Choice (L : Atlas V I) (F : Family V) where
  M : Menu
  h : I → ℝ
  v : I → ℝ
  k : ℝ
  G : Finset V → V → V → Prop
  nn : 0 ≤ k
  top : k ≤ 1
  ok : ∀ i ∈ L.J, 0 ≤ h i ∧ h i ≤ M.cut M.n ∧ 0 ≤ v i
  distinct : ∀ A x y, G A x y → x ≠ y
  bound : ∀ A x y, G A x y → k*F.prob A y ≤ F.nextProb A x y ∧
    k*F.prob A x ≤ F.nextProb A y x

def reward (P : Choice L F) (j : ℕ) : ℝ :=
  if 0 < j ∧ j+1 < F.m then
    (j:ℝ)*P.k^2*F.expect (j-1) (fun A =>
      ∑ i ∈ L.J, estimate P.M (F.prob A) (P.G A) (P.h i) (P.v i) (L.line i))
  else 0

theorem step_reward (P : Choice L F) (hl : L.legal F)
    (j : ℕ) (hj : j < F.m) :
    reward P j ≤ F.expect j (Z P.M F)-F.expect (j+1) (Z P.M F) := by
  unfold reward
  split
  next h =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.succ_sub_one,Nat.cast_succ]
      exact weighted_reveal L P.M F P.G P.h P.v P.nn P.top P.ok
        P.distinct P.bound hl h.2
  next =>
    rw [F.succ_expect,← F.expect_sub]
    rw [← F.expect_const hj.le 0]
    apply F.expect_mono
    intro A ha
    by_cases h : j+1 < F.m
    · have e := lift_charge (F.law ha h) (fun _ hi => P.M.weight hi) P.M.pos
        (fun _ _ => 0) (by intros;norm_num) (by intro x y hy;exact False.elim (lt_irrefl (0:ℝ) hy))
      simpa only [Z,Family.nextProb,Family.step,zero_mul,mul_zero,sum_const_zero] using e
    · have hm : j+1 = F.m := by omega
      have hz : ∀ B, F.Valid B (j+1) → ∀ x, F.prob B x = 0 := by
        intro B hb x
        simp [Family.prob,hb.1,hm]
      have zs : F.step (Z P.M F) A = 0 := by
        apply sum_eq_zero
        intro x _
        rcases (F.nn A x).eq_or_lt with e|e
        · rw [← e,zero_mul]
        unfold Z lifted stack potential
        apply mul_eq_zero_of_right
        apply sum_eq_zero
        intro i hi
        dsimp only
        rewrite [show (∑ y, cap (P.M.cut (i+1)) (F.prob (insert x A) y)) = 0 by
          simp [hz _ (F.valid_insert ha e),cap_zero (P.M.pos i (mem_range.mp hi)).le]]
        ring
      rw [zs,sub_zero]
      unfold Z lifted
      apply stack_pos (fun _ hi => P.M.weight hi)
      intro i hi
      unfold potential
      apply sum_nonneg
      intro x _
      exact add_nonneg (le_min (F.nn _ _) (P.M.pos i hi).le)
        (mul_nonneg (F.nn _ _) (le_max_right _ _))

end Ranked
end Reveal
