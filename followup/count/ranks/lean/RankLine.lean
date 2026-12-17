import RankCubes

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! A finite family of sites on one line. Products with any excluded
pair or repeated site can be thrown away before taking a cubic bound. -/
variable {V : Type}

def pairs (s : Finset V) (b : V → ℝ) (E : V → V → ℝ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, b x*b y*E x y
def tris (s : Finset V) (b : V → ℝ) (T : V → V → V → ℝ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, b x*b y*b z*T x y z

theorem rotate (s : Finset V) (f : V → V → V → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z =
    ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f y z x := by
  rw [sum_comm (f:=fun x y => ∑ z ∈ s, f y z x)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

theorem one_pair (s : Finset V) (b : V → ℝ) (E : V → V → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, b x*b y*b z*E x y) =
      (∑ i ∈ s, b i)*pairs s b E := by
  unfold pairs
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro z _
  ring

theorem triple_union (s : Finset V) (b : V → ℝ)
    (E : V → V → ℝ) (T : V → V → V → ℝ)
    (hb : ∀ x, 0 ≤ b x)
    (ht : ∀ x y z, 1 - E x y - E y z - E z x ≤ T x y z) :
    (∑ x ∈ s, b x)^3-3*(∑ x ∈ s, b x)*pairs s b E ≤ tris s b T := by
  let f := fun x y z => b x*b y*b z*E x y
  have a : (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z) =
      (∑ i ∈ s, b i)*pairs s b E := one_pair s b E
  have c := (rotate s f).symm.trans a
  have d := (rotate s (fun x y z => f y z x)).symm.trans c
  have u : (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s,
      (b x*b y*b z - f x y z - f y z x - f z x y)) ≤ tris s b T := by
    unfold tris
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    apply sum_le_sum
    intro z _
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (ht x y z)
      (mul_nonneg (mul_nonneg (hb x) (hb y)) (hb z))]
  simp only [sum_sub_distrib,← mul_sum,← sum_mul] at u
  rw [a,c,d] at u
  linarith only [u]

theorem line (s : Finset V) (b : V → ℝ)
    (E : V → V → ℝ) (T : V → V → V → ℝ)
    (hb : ∀ x, 0 ≤ b x) (he : ∀ x y, 0 ≤ E x y)
    (hn : ∀ x y z, 0 ≤ T x y z)
    (ht : ∀ x y z, 1 - E x y - E y z - E z x ≤ T x y z)
    {v : ℝ} (hv : 0 ≤ v) :
    3*v^2*(∑ x ∈ s, b x) - 2*v^3 - 6*v*pairs s b E ≤ tris s b T := by
  apply cut_cube (sum_nonneg fun i _ => hb i) hv _ _ (triple_union s b E T hb ht)
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hb x) (hb y)) (he x y)
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hb x) (hb y)) (hb z)) (hn x y z)

end Ranked
end Reveal
