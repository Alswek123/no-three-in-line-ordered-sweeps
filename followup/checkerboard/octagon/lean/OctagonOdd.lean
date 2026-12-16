import OctagonForward
import OctagonQuadratic

namespace CheckSquare
open Prellberg Prellberg.Conic Board Board.Grid
noncomputable section

def oddSide (z : ℝ) (m : ℕ) := 2*⌊(m:ℝ)/z⌋₊+1

/-- No padding for the inverse map if the colour can be chosen. -/
theorem inverse_sharp {m k a : ℕ} (hk : k ≤ 2*a+1) :
    most (octagon m k) ≤ D (2*a+1) := by
  let e := (1-(m:ℤ))%2
  have he : e=0 ∨ e=1 := by unfold e; omega
  have hD : Dmono (2*a+1) e ≤ D (2*a+1) := by
    rcases he with h|h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _
  refine le_trans ?_ hD
  obtain ⟨T,h,leg,c⟩ := isMax (octagon m k)
  rw [← c]
  change _ ≤ most (cells (2*a+1) e)
  refine move (f:=unfoldBoard m (2*a) 0) ?_ ?_ ?_ leg
  · intro p hp
    have b := (Finset.mem_filter.mp (h hp)).2
    simp only [abs_le] at b
    simp only [unfoldBoard,cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico]
    unfold e
    omega
  · intro p hp q hq eq
    simp only [unfoldBoard,Prod.mk.injEq] at eq
    exact Prod.ext (by omega) (by omega)
  intro p hp q hq r hr eq
  have d : det (unfoldBoard m (2*a) 0 p) (unfoldBoard m (2*a) 0 q)
      (unfoldBoard m (2*a) 0 r) = -2 * det p q r := by
    simp only [unfoldBoard,Prellberg.Conic.det]; ring
  rw [eq] at d
  omega

theorem inverse (m : ℕ) {z : ℝ} (hz : 0 < z) : O z m ≤ D (oddSide z m) := by
  unfold oddSide O
  apply inverse_sharp
  have x := Nat.floor_le (show (0:ℝ) ≤ 2*m/z by positivity)
  have y := Nat.lt_floor_add_one ((m:ℝ)/z)
  have v : (↑⌊(2*m:ℝ)/z⌋₊:ℝ) < 2*(↑⌊(m:ℝ)/z⌋₊:ℝ)+2 := by
    rw [mul_div_assoc] at x ⊢
    linarith only [x,y]
  have h : ⌊(2*m:ℝ)/z⌋₊ < 2*⌊(m:ℝ)/z⌋₊+2 := by exact_mod_cast v
  omega

lemma D_upper (r : Root) {n : ℕ} (hn : 1 ≤ n) :
    (D n:ℝ) ≤ (n:ℝ)*alpha r + 17/(10*n) := by
  have b (e : ℤ) (he : e=0 ∨ e=1) :
      (Dmono n e:ℝ) ≤ (n:ℝ)*alpha r + 17/(10*n) := by
    refine le_trans (integer_bound n e he) ?_
    rw [lp_eq _ he]
    exact upper_rate r n hn e
  rw [D,Nat.cast_max]
  exact max_le (b 0 (Or.inl rfl)) (b 1 (Or.inr rfl))

theorem misses (r : Root) (m : ℕ)
    (h : 1/2+17/(20*alpha r*(oddSide (alpha r) m:ℝ)) <
      (m:ℝ)/alpha r - ↑⌊(m:ℝ)/alpha r⌋₊) : O (alpha r) m < 2*m := by
  let n := oddSide (alpha r) m
  have hn : 1 ≤ n := by unfold n oddSide; omega
  have nv : 0 < (n:ℝ) := by positivity
  have hz := alpha_pos r
  have eq : (n:ℝ) = 2*(↑⌊(m:ℝ)/alpha r⌋₊:ℝ)+1 := by simp [n,oddSide]
  have c : (n:ℝ)*alpha r + 17/(10*n) < 2*m := by
    change 1/2+17/(20*alpha r*(n:ℝ)) < _ at h
    have w := mul_lt_mul_of_pos_right h (show 0 < 2*alpha r by positivity)
    rw [show (1/2+17/(20*alpha r*(n:ℝ)))*(2*alpha r) =
      alpha r + 17/(10*n) by field_simp;ring,
      sub_mul,show (m:ℝ)/alpha r*(2*alpha r) = 2*m by field_simp;ring] at w
    linarith only [w,congrArg (fun x : ℝ => x*alpha r) eq]
  have u : (O (alpha r) m:ℝ) ≤ D n := Nat.cast_le.mpr (inverse m hz)
  exact_mod_cast (u.trans (D_upper r hn)).trans_lt c

#print axioms CheckSquare.inverse
#print axioms CheckSquare.misses
end
end CheckSquare
