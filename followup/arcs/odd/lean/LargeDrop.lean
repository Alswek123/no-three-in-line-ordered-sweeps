import LargeContactBound

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} (L : Graphs ι K) {p : Bi K}

/-- Divide off a graph after subtracting the restriction. This controls
directions of degree loss without introducing points at infinity. -/
theorem degree_drop (s : Finset ι)
    (h : ∀ i ∈ s, (p.eval (L.line i)).natDegree < td p) :
    s.card ≤ td p := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    have hd := h i (mem_insert_self ..)
    obtain ⟨v,hv⟩ := X_sub_C_dvd_sub_C_eval (a:=L.line i) (p:=p)
    change p-C (p.eval (L.line i)) = L.eqn i * v at hv
    have e : td (L.eqn i*v) = td p := by
      apply le_antisymm
      · rw [← hv]
        exact (td_sub_le ..).trans (max_le le_rfl ((td_C _).le.trans hd.le))
      have f := td_add_le (L.eqn i*v) (C (p.eval (L.line i)))
      rw [← hv,sub_add_cancel,td_C,hv] at f
      omega
    have ne : v ≠ 0 := by rintro rfl;rw [mul_zero,td_zero] at e;omega
    rw [td_mul (L.eqn_ne _) ne,L.eqn_deg] at e
    rw [card_insert_of_not_mem hi]
    by_cases d : td v = 0
    · by_contra! n
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by omega)
      have ij : j ≠ i := by rintro rfl;exact hi hj
      have nv : v.eval (L.line j) ≠ 0 := ((unit_td ne d).map (evalRingHom (L.line j))).ne_zero
      have t := natDegree_sub_le (p.eval (L.line j)) (p.eval (L.line i))
      have g := congrArg (eval (L.line j)) hv
      rw [eval_sub,eval_C,eval_mul,L.eqn_eval] at g
      rw [g,natDegree_mul (sub_ne_zero.mpr (L.different ij)) nv,L.sep ij] at t
      have := h j (mem_insert_of_mem hj)
      omega
    suffices s.card ≤ td v by omega
    apply ih
    intro j hj
    have ij : j ≠ i := by rintro rfl;exact hi hj
    by_cases nv : v.eval (L.line j) = 0
    · rw [nv,natDegree_zero];omega
    have t := natDegree_sub_le (p.eval (L.line j)) (p.eval (L.line i))
    have g := congrArg (eval (L.line j)) hv
    rw [eval_sub,eval_C,eval_mul,L.eqn_eval] at g
    rw [g,natDegree_mul (sub_ne_zero.mpr (L.different ij)) nv,L.sep ij] at t
    have := h j (mem_insert_of_mem hj)
    omega

theorem drop_lines [Fintype ι] (p : Bi K) :
    #{i | (p.eval (L.line i)).natDegree ≠ td p} ≤ td p := by
  apply degree_drop
  intro i hi
  exact lt_of_le_of_ne (td_eval (L.small _)) (mem_filter.mp hi).2

end Larger

end OddSecants
