import ContactMask

namespace ContactBoard
open Board Board.Profile Prellberg Prellberg.Conic CheckSquare
noncomputable section

variable {n m : ℕ} {r : Root}

structure Fit (z : ℝ) (m n : ℕ) : Prop where
  width : 1 ≤ m
  side : 1 ≤ n
  odd : (n:ℤ)%2=1
  room : ⌊(2*m:ℝ)/z⌋₊ ≤ n
  upper : (n:ℝ) ≤ 2*m
  shift : |z*((n:ℝ)/2)-m| ≤ 1

theorem fit (r : Root) (hm : 1 ≤ m) : Fit (alpha r) m (oddSide (alpha r) m) := by
  let n := oddSide (alpha r) m
  have e : (n:ℝ) = 2*(↑⌊(m:ℝ)/alpha r⌋₊:ℝ)+1 := by simp [n,oddSide]
  have hz := alpha_pos r
  have f := Nat.floor_le (show 0 ≤ (m:ℝ)/alpha r by positivity)
  have a := Nat.lt_floor_add_one ((m:ℝ)/alpha r)
  have l := (le_div_iff₀ hz).mp f
  have t := (div_lt_iff₀ hz).mp a
  have d := congrArg (fun x : ℝ => x*alpha r) e
  refine ⟨hm,by unfold oddSide;omega,by unfold oddSide;omega,?_,?_,?_⟩
  · have b := (le_div_iff₀ hz).mp (Nat.floor_le (show 0 ≤ (2*m:ℝ)/alpha r by positivity))
    have q : (↑⌊(2*m:ℝ)/alpha r⌋₊:ℝ) < (n:ℝ)+1 := by
      apply lt_of_mul_lt_mul_right _ hz.le
      linarith only [b,d,t]
    have : ⌊(2*m:ℝ)/alpha r⌋₊ < n+1 := by exact_mod_cast q
    exact Nat.le_of_lt_succ this
  · have lt : (m:ℝ)/alpha r < m := by
      rw [div_lt_iff₀ hz]
      have p := mul_lt_mul_of_pos_left (alpha_range r).1 (by positivity : 0 < (m:ℝ))
      linarith
    have ll : ⌊(m:ℝ)/alpha r⌋₊ < m := by exact_mod_cast f.trans_lt lt
    exact_mod_cast (show oddSide (alpha r) m ≤ 2*m by unfold oddSide;omega)
  rw [abs_le]
  constructor <;> linarith only [l,t,d,(alpha_range r).2]

theorem scaled_diff {z : ℝ} (h : Fit z m n) (i : ℤ)
    (v : |(2*(i:ℝ)+1-m)/n| ≤ 1) :
    |atCell z m i-(2*(i:ℝ)+1-m)/n| ≤ 1/(m:ℝ) := by
  have a := h.width
  have b := h.side
  rw [show atCell z m i-(2*(i:ℝ)+1-m)/n =
      (z*((n:ℝ)/2)-m)*((2*(i:ℝ)+1-m)/n)/m by unfold atCell;field_simp;ring,
      abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),abs_mul]
  exact div_le_div_of_nonneg_right
    (by simpa using mul_le_mul h.shift v (abs_nonneg _) zero_le_one) (Nat.cast_nonneg m)

lemma sorted_diff {x y a b t : ℝ} (hx : |x-a| ≤ t) (hy : |y-b| ≤ t) :
    |first a b-first x y|+|last a b-last x y| ≤ 2*t := by
  have u := abs_le.mp ((abs_abs_sub_abs_le x a).trans hx)
  have v := abs_le.mp ((abs_abs_sub_abs_le y b).trans hy)
  have f : |first a b-first x y| ≤ t := by
    unfold first
    rw [abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  have g : |last a b-last x y| ≤ t := by
    unfold last
    rw [abs_le]
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  linarith only [f,g]

end
end ContactBoard
