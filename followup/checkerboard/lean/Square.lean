import Optimum
open intervalIntegral
namespace Board
noncomputable section

/-- Centered square coordinates. With these scalings all four projection caps are one. -/
def SquareCover (A B C D : ℝ → ℝ) :=
  ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → 1 ≤ A u + B v + C ((u+v)/2) + D ((u-v)/2)

def ValidPrice (A : ℝ → ℝ) := Continuous A ∧ ∀ x : ℝ, |x| ≤ 1 → 0 ≤ A x
def toll (A : ℝ → ℝ) := ∫ t in (-1:ℝ)..1, A t
def folded (A B : ℝ → ℝ) (t : ℝ) := (A (t-1)+A (1-t)+B (t-1)+B (1-t))/4
def expandFee (P : ℝ → ℝ) (t : ℝ) := P (1-|t|)

theorem fold_both {A B C D : ℝ → ℝ} (hc : SquareCover A B C D) :
    Covers (folded C D) (folded A B) := by
  intro x z a b c
  let u := x-z
  let v := x+z-2
  have hu : |u| ≤ 1 := abs_le.mpr (by unfold u; constructor <;> linarith)
  have hv : |v| ≤ 1 := abs_le.mpr (by unfold v; constructor <;> linarith)
  have sym (i j : ℝ) (hi : |i| ≤ 1) (hj : |j| ≤ 1) :
      4 ≤ A i + A (-i) + B i + B (-i) + (A j + A (-j) + B j + B (-j)) +
        (C ((i+j)/2) + C (-((i+j)/2)) + D ((i+j)/2) + D (-((i+j)/2))) +
        (C ((i-j)/2) + C (-((i-j)/2)) + D ((i-j)/2) + D (-((i-j)/2))) := by
    have ni : |-i| ≤ 1 := by rwa [abs_neg]
    have nj : |-j| ≤ 1 := by rwa [abs_neg]
    have h₁ := hc i j hi hj
    have h₂ := hc i (-j) hi nj
    have h₃ := hc (-i) j ni hj
    have h₄ := hc (-i) (-j) ni nj
    have h₅ := hc j i hj hi
    have h₆ := hc j (-i) hj ni
    have h₇ := hc (-j) i nj hi
    have h₈ := hc (-j) (-i) nj ni
    ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  have H := sym u v hu hv
  unfold u v at H
  unfold folded
  ring_nf at H ⊢
  linarith only [H]

theorem fold_valid {A B : ℝ → ℝ} (ha : ValidPrice A) (hb : ValidPrice B) :
    Continuous (folded A B) ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ folded A B t := by
  obtain ⟨ca,pa⟩ := ha
  obtain ⟨cb,pb⟩ := hb
  unfold folded
  constructor
  · fun_prop
  intro t ht
  have h : |t-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
  have k : |1-t| ≤ 1 := by rwa [abs_sub_comm]
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (pa _ h) (pa _ k)) (pb _ h)) (pb _ k))
    (by norm_num)

theorem split_toll {A : ℝ → ℝ} (ha : Continuous A) :
    prim (fun t => A (t-1)) 1 + prim (fun t => A (1-t)) 1 = toll A := by
  unfold prim toll
  simp_rw [sub_eq_add_neg]
  rw [integral_comp_add_right,show (fun t : ℝ => A (1+ -t)) = fun t => A ((-1)*t+1) by
    ext t; congr 1; ring,integral_comp_mul_add A (by norm_num : (-1:ℝ) ≠ 0)]
  norm_num [smul_eq_mul]
  rw [← integral_symm]
  exact integral_add_adjacent_intervals (ha.intervalIntegrable _ _) (ha.intervalIntegrable _ _)

theorem prim_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    prim (fun t => f t+g t) 1 = prim f 1 + prim g 1 := by
  unfold prim
  exact integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem fold_cost {A B : ℝ → ℝ} (ha : Continuous A) (hb : Continuous B) :
    4 * prim (folded A B) 1 = toll A + toll B := by
  unfold folded
  rw [show ∀ F : ℝ → ℝ, prim (fun t => F t/4) 1 = prim F 1/4 by
        intro F; unfold prim; rw [integral_div],
      prim_add (by fun_prop) (by fun_prop),prim_add (by fun_prop) (by fun_prop),
      prim_add (by fun_prop) (by fun_prop)]
  linarith only [split_toll ha, split_toll hb]

theorem square_lower (r : Root) {A B C D : ℝ → ℝ}
    (ha : ValidPrice A) (hb : ValidPrice B) (hc : ValidPrice C) (hd : ValidPrice D)
    (h : SquareCover A B C D) :
    alpha r ≤ toll A + toll B + toll C + toll D := by
  obtain ⟨hp,pp⟩ := fold_valid hc hd
  obtain ⟨hq,pq⟩ := fold_valid ha hb
  have hh : alpha r ≤ 4*(prim (folded C D) 1 + prim (folded A B) 1) :=
    sharp_lower r hp hq pp pq (fold_both h)
  linarith only [hh,fold_cost ha.1 hb.1,fold_cost hc.1 hd.1]

end
end Board
