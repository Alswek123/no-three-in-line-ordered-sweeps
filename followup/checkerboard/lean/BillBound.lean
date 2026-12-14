import LineBill
import Bills
import Exceptional

open Board
namespace Board.Cash
noncomputable section

open Prellberg
variable {n k : ℕ} {e : ℤ} {w : ℤ × ℤ → ℝ}

theorem payment (hn : 1 ≤ n)
    (hw : feasible n e w) :
    (threshold:ℝ)*n*n*(∑ p ∈ cells n e, w p) ≤ (bill n e:ℝ) := by
  have hp : 0 < (n:ℤ) := by omega
  have ax (v : ℤ) : 0 ≤ (axis n v:ℝ) := by
    rw [axis_eval v hp]
    exact mul_nonneg (scale_pos hp).le (model.posQ _)
  have dg (v : ℤ) : 0 ≤ (diagonal n v:ℝ) := by
    rw [diagonal_eval v hp]
    exact mul_nonneg (scale_pos hp).le (model.posP _)
  obtain ⟨nw,hx,hy,hs,hd⟩ := hw
  have col (x : ℤ) (a : 0 ≤ x) (b : x < n) :
      1-(n:ℤ) ≤ coord n x ∧ coord n x ≤ n-1 ∧ (coord n x+n-1)%2=0 := by
    unfold coord
    omega
  have X := family axis ax nw 0 Prod.fst (fun q => coord n q.1) hx (by
    intro q hq
    simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at hq
    exact col _ hq.1.1.1 hq.1.1.2) (by intro q z t; dsimp only [coord] at t; omega)
  have Y := family axis ax nw 0 Prod.snd (fun q => coord n q.2) hy (by
    intro q hq
    simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at hq
    exact col _ hq.1.2.1 hq.1.2.2) (by intro q z t; dsimp only [coord] at t; omega)
  have S := family diagonal dg nw e (fun q => q.1+q.2) (fun q => q.1+q.2-n+1) hs (by
    intro q hq
    simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at hq
    dsimp only
    omega) (by intro q z t; dsimp only at t ⊢; omega)
  have D := family diagonal dg nw (((n:ℤ)-1-e)%2) (fun q => q.1-q.2) (fun q => q.1-q.2)
    hd (by
    intro q hq
    simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at hq
    dsimp only
    omega) (by intro q z t; dsimp only at t ⊢; omega)
  rw [Finset.mul_sum]
  have b := Finset.sum_le_sum (s:=cells n e) fun q hq =>
    mul_le_mul_of_nonneg_right (charge hn q hq) (nw q hq)
  refine b.trans ?_
  simp_rw [add_mul,Finset.sum_add_distrib]
  refine (add_le_add (add_le_add (add_le_add X Y) S) D).trans (le_of_eq ?_)
  unfold bill
  push_cast
  ring

theorem reject (hn : 1 ≤ n)
    (hw : feasible n e w) (eq : (∑ p ∈ cells n e, w p) = k)
    (test : excludes n k e) : False := by
  have b := payment hn hw
  rw [eq] at b
  unfold excludes at test
  exact (not_lt.mpr b) (by exact_mod_cast test)

end
end Board.Cash

namespace Prellberg
open Board.Short

/-- For every n ≥ 2 except the indicated colour at n=5, even arbitrary integral
multiplicities under just the four line constraints satisfy the signed bound. -/
theorem gap_numerical {r : Root} {n : ℕ} {e : ℤ} {w : ℤ × ℤ → ℝ}
    (hn : 2 ≤ n) (he : e=0 ∨ e=1) (ex : ¬(n=5 ∧ e=1))
    (hw : feasible n e w) (hm : multiples n e 1 w) {k : ℕ}
    (eq : (∑ p ∈ cells n e, w p) = k) :
    (k:ℝ) < n*alpha r - 1/(3000*Real.sqrt n) := by
  by_contra! h
  have hit := exceptional (r:=r) (by omega : 1 ≤ n) he hw hm eq (by linarith)
  exact Cash.reject (by omega) hw eq (Cash.checked hit (by omega) he ex)

#print axioms Prellberg.gap_numerical

end Prellberg
