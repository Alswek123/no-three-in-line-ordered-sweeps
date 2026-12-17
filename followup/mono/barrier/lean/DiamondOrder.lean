import DiamondClip

open Finset
noncomputable section
namespace Reveal
namespace Diamond

/-! A sorted site type represents any specified total order on the sites. -/

variable {V : Type} [LinearOrder V] (p : V → ℝ) (s : Finset V)

def late (x y z : V) : ℝ :=
  if y < x ∧ z < x ∧ y ≠ z then p x*p y*p z else 0

def err (t : ℝ) (x y z : V) : ℝ :=
  if x = y then t*p y*p z else 0

def risk (x : V) : ℝ :=
  (∑ y ∈ s, ∑ z ∈ s, if y < x ∧ z < x ∧ y ≠ z then p y*p z else 0)/2

def amount : ℝ := ∑ x ∈ s, p x*risk p s x

variable {p} {t : ℝ}

theorem late_nonneg (hp : ∀ x, 0 ≤ p x) (x y z : V) :
    0 ≤ late p x y z := by
  unfold late
  split
  · exact mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _)
  exact le_rfl

theorem err_nonneg (hp : ∀ x, 0 ≤ p x) (ht : 0 ≤ t) (x y z : V) :
    0 ≤ err p t x y z := by
  unfold err
  split
  · exact mul_nonneg (mul_nonneg ht (hp _)) (hp _)
  exact le_rfl

theorem each_triple (hp : ∀ x, 0 ≤ p x) (ht : 0 ≤ t) (h : ∀ x, p x ≤ t) (x y z : V) :
    p x*p y*p z ≤ late p x y z + late p y z x + late p z x y +
      err p t x y z + err p t y z x + err p t z x y := by
  have hx := late_nonneg hp x y z
  have hy := late_nonneg hp y z x
  have hz := late_nonneg hp z x y
  have ex := err_nonneg hp ht x y z
  have ey := err_nonneg hp ht y z x
  have ez := err_nonneg hp ht z x y
  have H (a b c : V) : p a*p b*p c ≤ t*p b*p c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h a) (hp b)) (hp c)
  by_cases e : x = y
  · have h₀ : err p t x y z = t*p y*p z := if_pos e
    linarith [H x y z]
  by_cases f : y = z
  · have h₀ : err p t y z x = t*p z*p x := if_pos f
    linarith [H y z x]
  by_cases g : z = x
  · have h₀ : err p t z x y = t*p x*p y := if_pos g
    linarith [H z x y]
  rcases lt_or_gt_of_ne e with h₁|h₁
  · rcases lt_or_gt_of_ne f with h₂|h₂
    · have h₀ : late p z x y = p z*p x*p y := if_pos ⟨h₁.trans h₂,h₂,e⟩
      linarith
    · have h₀ : late p y z x = p y*p z*p x := if_pos ⟨h₂,h₁,g⟩
      linarith
  · rcases lt_or_gt_of_ne g with h₂|h₂
    · have h₀ : late p x y z = p x*p y*p z := if_pos ⟨h₁,h₂,f⟩
      linarith
    · have h₀ : late p z x y = p z*p x*p y := if_pos ⟨h₂,h₁.trans h₂,e⟩
      linarith

omit [LinearOrder V] in
theorem cyclic (f : V → V → V → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f y z x) =
    (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]

theorem sum_late (p : V → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, late p x y z) = 2*amount p s := by
  unfold amount risk late
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [show ∀ a b : ℝ, 2*(a*(b/2)) = a*b by intros; ring]
  simp_rw [mul_sum,mul_ite,mul_zero,mul_assoc]

theorem sum_err (p : V → ℝ) (t : ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, err p t x y z) = t*(∑ x ∈ s, p x)^2 := by
  rw [sum_comm]
  unfold err
  rw [sq,← mul_assoc]
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro y hy
  rw [sum_comm]
  simp [hy,mul_comm,mul_left_comm,mul_assoc]

theorem order_cube (hp : ∀ x, 0 ≤ p x) (ht : 0 ≤ t) (h : ∀ x, p x ≤ t) :
    (∑ x ∈ s, p x)^3 - 3*t*(∑ x ∈ s, p x)^2 ≤ 6*amount p s := by
  have H := sum_le_sum (s:=s) fun x _ => sum_le_sum (s:=s) fun y _ =>
    sum_le_sum (s:=s) fun z _ => each_triple hp ht h x y z
  have turn (f : V → V → V → ℝ) :
      (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f z x y) =
      (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z) :=
    (cyclic s (fun x y z => f y z x)).trans (cyclic s f)
  have E : (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, p x*p y*p z) = (∑ x ∈ s, p x)^3 := by
    simp only [pow_succ,pow_zero,mul_one,one_mul,sum_mul,mul_sum,mul_assoc,mul_comm,mul_left_comm]
  simp only [sum_add_distrib] at H
  rw [E,turn (late p),cyclic s (late p),turn (err p t),cyclic s (err p t),
    sum_err,sum_late] at H
  linarith

end Diamond
end Reveal
