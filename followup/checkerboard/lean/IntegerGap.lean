import BillBound
import Board22

/-! Signed finite bound with its unique exceptional board. -/
open Board Board.Grid
namespace Prellberg
open Conic

theorem gap_four {r : Root} {n : ℕ} {e : ℤ} {S : Finset Point}
    (hn : 1 ≤ n) (he : e=0 ∨ e=1) (ex : ¬(n=5 ∧ e=1)) (sub : S ⊆ cells n e)
    (hw : feasible n e (fun p => if p ∈ S then 1 else 0)) :
    (S.card:ℝ) < n*alpha r-1/(3000*Real.sqrt n) := by
  by_cases h : n = 1
  · subst n
    have sm : S.card ≤ 1 := by
      have H : S ⊆ {(0,0)} := by
        intro q hq
        have m := sub hq
        simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,
          Nat.cast_one] at m
        rw [Finset.mem_singleton,Prod.ext_iff]
        exact ⟨by change q.1=0; omega,by change q.2=0; omega⟩
      simpa using Finset.card_le_card H
    norm_num
    linarith only [(alpha_range r).1,show (S.card:ℝ) ≤ 1 by exact_mod_cast sm]
  refine gap_numerical (by omega) he ex hw ?_ ?_
  · intro p _
    by_cases h : p ∈ S
    · exact ⟨1,by simp [h]⟩
    exact ⟨0,by simp [h]⟩
  · rw [← Finset.sum_subset sub (by intro x _ hx; simp [hx])]
    simp

theorem attained (n : ℕ) (e : ℤ) : ∃ S : Finset Point,
    S ⊆ cells n e ∧ noThree S ∧ Dmono n e = S.card := by
  classical
  have ne : (cells n e).powerset.Nonempty := ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨S,hS,t⟩ := Finset.exists_mem_eq_sup _ ne
    (fun S => if _ : noThree S then S.card else 0)
  change Dmono n e = _ at t
  split at t
  · exact ⟨S,Finset.mem_powerset.mp hS,by assumption,t⟩
  exact ⟨∅,Finset.empty_subset _,by simp [noThree],by simpa using t⟩

theorem five : Dmono 5 1 = 8 := by
  let l : List Point := [(0,1),(0,3),(1,0),(1,4),(3,0),(3,4),(4,1),(4,3)]
  have low : 8 ≤ Dmono 5 1 := by
    have sm : l.toFinset.card = 8 := by
      rw [List.toFinset_card_of_nodup (by decide +kernel)]
      rfl
    rw [← sm]
    refine counted ?_ (Board22.triples_sound l (by decide +kernel))
    have ok : ∀ p ∈ l, 0 ≤ p.1 ∧ p.1 < 5 ∧ 0 ≤ p.2 ∧ p.2 < 5 ∧ (p.1+p.2)%2=1 := by
      decide +kernel
    intro p hp
    simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico]
    have := ok p (List.mem_toFinset.mp hp)
    omega
  obtain ⟨r⟩ := rootExists
  have b := integer_bound 5 1 (Or.inr rfl)
  rw [lp_eq 5 (Or.inr rfl)] at b
  have high : (Dmono 5 1:ℝ) < 9 := by
    have u := b.trans (upper_rate r 5 (by decide) 1)
    norm_num at u
    linarith [(alpha_range r).2]
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast high)) low

/-- For the determinant formulation, the sole exception really is above the line. -/
theorem integer_gap :
    ∃ z : ℝ, middleRoot z ∧
    (∀ n : ℕ, 1 ≤ n → ∀ e : ℤ, (e=0 ∨ e=1) → ¬(n=5 ∧ e=1) →
      (Dmono n e:ℝ) < n*z-1/(3000*Real.sqrt n) ∧ Dmono n e ≤ ⌊n*z⌋₊) ∧
    Dmono 5 1 = 8 ∧ 5*z < 8 := by
  obtain ⟨r⟩ := rootExists
  refine ⟨alpha r,root_order r,?_,five,by linarith [(alpha_range r).2]⟩
  intro n hn e he ex
  obtain ⟨S,sub,leg,eq⟩ := attained n e
  rw [eq]
  have h := gap_four (r:=r) hn he ex sub (indicator_feasible sub leg).1
  exact ⟨h,Nat.le_floor (h.le.trans (sub_le_self _ (by positivity)))⟩

#print axioms Prellberg.five
#print axioms Prellberg.gap_four
#print axioms Prellberg.integer_gap
end Prellberg
