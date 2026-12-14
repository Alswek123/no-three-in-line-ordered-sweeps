import Reduction

namespace Board
noncomputable section

/-- Multiplication of the polynomial represented by a divided difference by X. -/
def DD.shift (D : DD) : DD where
  f a := a * D.f a
  g a b := a * D.g a b + D.f b
  h a b c := a * D.h a b c + D.g b c
  k a b c := a * D.k a b c + D.h a b c
  gdiff a b := by linear_combination a * D.gdiff a b
  hdiff a b c := by linear_combination a * D.hdiff a b c + D.gdiff b c
  hdiff' a b c := by linear_combination a * D.hdiff' a b c
  kdiff a b c := by linear_combination a * D.kdiff a b c + D.hdiff a b c
  kdiff' a b c := by linear_combination a * D.kdiff' a b c + D.hdiff' a b c

def powerDD : ℕ → DD
  | 0 => ⟨fun _ => 1,fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,
           by intros; ring,by intros; ring,by intros; ring,by intros; ring,by intros; ring⟩
  | n+1 => (powerDD n).shift

theorem power_f (n : ℕ) (x : ℝ) : (powerDD n).f x = x^n := by
  induction n with
  | zero => simp [powerDD]
  | succ n ih => simp only [powerDD, DD.shift,ih,pow_succ']

theorem power_g (n : ℕ) (x : ℝ) :
    (powerDD (n+1)).g x x = (n+1:ℝ) * x^n := by
  induction n with
  | zero => simp [powerDD,DD.shift]
  | succ n ih =>
    change x*(powerDD (n+1)).g x x + (powerDD (n+1)).f x = _
    rw [ih,power_f,Nat.cast_succ,pow_succ]
    ring

theorem power_h (n : ℕ) (x : ℝ) :
    (powerDD (n+2)).h x x x = ((n+2:ℝ)*(n+1)/2) * x^n := by
  induction n with
  | zero => norm_num [powerDD,DD.shift]
  | succ n ih =>
    change x*(powerDD (n+2)).h x x x + (powerDD (n+2)).g x x = _
    rw [ih,power_g (n+1),Nat.cast_succ,pow_succ]
    ring

/-- Complete homogeneous polynomials. Each recursion separates monomials
containing the first variable from those independent of it. -/
def H₂ (x y : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => x*H₂ x y n + y^(n+1)
def H₃ (x y z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => x*H₃ x y z n + H₂ y z (n+1)
def H₄ (w x y z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => w*H₄ w x y z n + H₃ x y z (n+1)

theorem hg (n : ℕ) (x y : ℝ) : (powerDD (n+1)).g x y = H₂ x y n := by
  induction n with
  | zero => simp [powerDD,DD.shift,H₂]
  | succ n ih =>
    change x*(powerDD (n+1)).g x y + (powerDD (n+1)).f y = _
    rw [ih,power_f,H₂]

theorem hh (n : ℕ) (x y z : ℝ) : (powerDD (n+2)).h x y z = H₃ x y z n := by
  induction n with
  | zero => simp [powerDD,DD.shift,H₃]
  | succ n ih =>
    change x*(powerDD (n+2)).h x y z + (powerDD (n+2)).g y z = _
    rw [ih,hg (n+1),H₃]

theorem hk (n : ℕ) (x y z : ℝ) :
    (powerDD (n+3)).k x y z = H₄ x x y z n := by
  induction n with
  | zero => simp [powerDD,DD.shift,H₄]
  | succ n ih =>
    change x*(powerDD (n+3)).k x y z + (powerDD (n+3)).h x y z = _
    rw [ih,hh (n+1),H₄]

end
end Board
