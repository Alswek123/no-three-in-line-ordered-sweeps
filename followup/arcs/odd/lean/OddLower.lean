import OddRank

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {ι : Type*}

def byPoly (p : K[X]) (n : ℕ) : degreeLT K n →ₗ[K] K[X] where
  toFun x := p * x.val
  map_add' a b := by simp [mul_add]
  map_smul' r a := by simp [mul_smul_comm]

theorem tri_down (n : ℕ) : tri n = tri (n-1)+n := by
  cases n with
  | zero => simp
  | succ k => rw [tri_succ,Nat.add_sub_cancel,add_comm]

namespace Data
variable (R : Data ι K)

theorem step_loss (h : R.Compatible) (s : Finset ι) (d : ℕ) (i : ι) (hi : i ∉ s) :
    finrank K (R.solutions s d) ≤
      finrank K (R.solutions (insert i s) d) + (d+1-s.card+2*R.h i) := by
  let p := ∏ j ∈ s,(R.L.line i - R.L.line j)
  have pn : p ≠ 0 := R.L.res_nonzero s i hi
  have pd : p.natDegree = s.card := R.L.res_deg s i hi
  let n := d+1-s.card+2*R.h i
  rw [R.sol_insert]
  have b := loss_bound (V:=Pairs K d) (A:=degreeLT K n) (W:=K[X]) (R.solutions s d) (R.step d i) (byPoly p n)
  rw [line_rank] at b
  apply b
  intro z hz
  have hdv : p ∣ R.step d i z := h s i hi _ _ ((R.sol_mem).mp hz)
  obtain ⟨w,hw⟩ := hdv
  have hmem : w ∈ degreeLT K n := by
    by_cases h0 : w = 0
    · simp [h0]
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt h0]
    have q := R.step_deg i z
    rw [hw,natDegree_mul pn h0,pd] at q
    unfold n
    omega
  exact ⟨⟨w,hmem⟩,hw.symm⟩

theorem lower_partial (h : R.Compatible) (s : Finset ι) (d : ℕ) :
    tri (d+1) + tri (d+1-s.card) ≤
      finrank K (R.solutions s d) + 2 * ∑ i ∈ s,R.h i := by
  induction s using Finset.induction_on with
  | empty =>
    have ht : R.solutions ∅ d = ⊤ := by
      ext1 z
      simp [sol_mem,fit]
    rw [ht,finrank_top,pairs_rank]
    simp
    omega
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi,sum_insert hi]
    have hl := R.step_loss h s d i hi
    have ht := tri_down (d+1-s.card)
    rw [← Nat.sub_sub]
    omega

theorem lower (h : R.Compatible) (s : Finset ι) (d : ℕ) :
    tri (d+1) ≤ finrank K (R.solutions s d) + 2 * ∑ i ∈ s,R.h i :=
  (Nat.le_add_right _ _).trans (R.lower_partial h s d)

def Nonzero (s : Finset ι) (d : ℕ) : Prop :=
  ∃ g u, td g ≤ d ∧ td u ≤ d ∧ R.fit s g u ∧ (g ≠ 0 ∨ u ≠ 0)

theorem has_pair (h : R.Compatible) (s : Finset ι) (d : ℕ)
    (hl : 2 * ∑ i ∈ s,R.h i < tri (d+1)) : R.Nonzero s d := by
  have l := R.lower h s d
  by_contra hn
  have hz : R.solutions s d = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hm
    rw [Submodule.mem_bot]
    by_contra hne
    apply hn
    refine ⟨z.1.val,z.2.val,plane_succ.mp z.1.2,plane_succ.mp z.2.2,
      R.sol_mem.mp hm,?_⟩
    by_contra! ha
    exact hne (Prod.ext (Subtype.ext ha.1) (Subtype.ext ha.2))
  rw [hz,finrank_bot (R:=K) (M:=Pairs K d)] at l
  omega

end Data
end OddSecants
