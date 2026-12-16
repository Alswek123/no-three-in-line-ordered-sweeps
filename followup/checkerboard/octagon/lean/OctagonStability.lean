import OctagonQuadratic
import OctagonForward

namespace CheckSquare
open Board Prellberg
noncomputable section
variable {n m k : ℕ}

def width (z : ℝ) (n : ℕ) := ⌊(n:ℝ)*(z/2)⌋₊+1

lemma rounding (m c : ℕ) :
    let b := (2*m-c-4)/4
    let s := 2*(m:ℝ)-c-6
    0 ≤ 2*(b:ℝ)*(s-2*b) ∧
      (max 0 s)^2/4-1 ≤ 2*(b:ℝ)*(s-2*b) := by
  let b := (2*m-c-4)/4
  let s := 2*(m:ℝ)-c-6
  change 0 ≤ 2*(b:ℝ)*(s-2*b) ∧ (max 0 s)^2/4-1 ≤ 2*(b:ℝ)*(s-2*b)
  by_cases h : 2*m ≤ c+6
  · have t : s ≤ 0 := by
      have u : 2*(m:ℝ) ≤ c+6 := by exact_mod_cast h
      unfold s
      linarith
    have a : b = 0 := by unfold b; omega
    rw [max_eq_left t,a]
    norm_num
  have w : (c:ℝ)+6 ≤ 2*(m:ℝ) := by exact_mod_cast (by omega : c+6 ≤ 2*m)
  have x : 4*(b:ℝ)+c+4 ≤ 2*(m:ℝ) := by
    exact_mod_cast (show 4*b+c+4 ≤ 2*m by unfold b; omega)
  have y : 2*(m:ℝ) ≤ 4*(b:ℝ)+c+8 := by
    exact_mod_cast (show 2*m ≤ 4*b+c+8 by unfold b; omega)
  have z : 2*(b:ℝ)+c+6 ≤ 2*(m:ℝ) := by
    exact_mod_cast (show 2*b+c+6 ≤ 2*m by unfold b; omega)
  have u : 0 ≤ s := by unfold s; linarith
  rw [max_eq_right u]
  constructor
  · exact mul_nonneg (by positivity) (by unfold s; linarith)
  have i : 0 ≤ 2-(s-4*b) := by unfold s; linarith
  have j : 0 ≤ 2+(s-4*b) := by unfold s; linarith
  linear_combination (1/4)*mul_nonneg i j

theorem width_spec (r : Root) (hn : 1 ≤ n) (c : ℕ) :
    Band r n (width (alpha r) n) ((2*width (alpha r) n-c-4)/4) := by
  let m := width (alpha r) n
  let b := (2*m-c-4)/4
  have a := alpha_pos r
  have l : (m:ℝ)-1 ≤ n*(alpha r/2) := by
    unfold m width
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact Nat.floor_le (by positivity)
  have y : (n:ℝ)*(alpha r/2) ≤ m := by
    unfold m width
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  refine ⟨hn,?_,l,y⟩
  by_cases h : b = 0
  · change (b:ℝ)/n ≤ _
    norm_num [h]
  have d : 4*(b:ℝ)+4 ≤ 2*m := by
    exact_mod_cast (show 4*b+4 ≤ 2*m by unfold b at *; omega)
  change (b:ℝ)/n ≤ _
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith only [d,l,mul_le_mul_of_nonneg_left (alpha_range r).2.le (Nat.cast_nonneg n),
    Nat.cast_nonneg (α:=ℝ) n]

/-- A quantitative square-root stability estimate, valid at each n. The
    capacity C can be replaced by the maximum on the entire square. -/
theorem stability (r : Root) (hn : 1 ≤ n) (hk : n+1 ≤ k) (C : ℕ)
    (hC : most (octagon (width (alpha r) n) k) ≤ C) :
    0.2375*(max 0 (2*(width (alpha r) n:ℝ)-C-6))^2 ≤
      n*((n:ℝ)*alpha r-D n) + 2.65 := by
  let m := width (alpha r) n
  let b := (2*m-C-4)/4
  let s := 2*(m:ℝ)-C-6
  have h : Band r n m b := width_spec r hn C
  have a : (D n:ℝ) + intensity n b * (2*b*(s-2*b)) ≤ (n:ℝ)*alpha r + 17/(10*n) := by
    refine le_trans ?_ (critical h hk)
    have p : (most (octagon m k):ℝ) ≤ C := Nat.cast_le.mpr hC
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by unfold s; linarith only [p]) (by positivity)) h.nn)
  have v : 0 < (n:ℝ) := by positivity
  have q := mul_le_mul_of_nonneg_left a v.le
  have w : (n:ℝ)*intensity n b = steep ((b:ℝ)/n) := mul_div_cancel₀ _ v.ne'
  rw [mul_add,← mul_assoc,w,mul_add,
    show (n:ℝ)*(17/(10*n)) = 1.7 by field_simp;ring] at q
  have f : 0 ≤ 2*(b:ℝ)*(s-2*b) ∧ (max 0 s)^2/4-1 ≤ 2*(b:ℝ)*(s-2*b) :=
    rounding m C
  have l := mul_le_mul_of_nonneg_right (steep_range (by positivity) h.small).1 f.1
  change 0.2375*(max 0 s)^2 ≤ _
  linarith only [q,l,f.2]

theorem square_stability (r : Root) (hn : 1 ≤ n) :
    let m := width (alpha r) n
    0.2375*(max 0 (2*(m:ℝ)-F m-6))^2 ≤ n*((n:ℝ)*alpha r-D n) + 2.65 := by
  let m := width (alpha r) n
  refine stability r hn (k:=n+1) le_rfl (F m) ?_
  obtain ⟨S,h,a,d⟩ := isMax (octagon m (n+1))
  rw [← d]
  exact bound (B:=square m) (h.trans (Finset.filter_subset _ _)) a

#print axioms CheckSquare.critical
#print axioms CheckSquare.stability
#print axioms CheckSquare.square_stability
end
end CheckSquare
