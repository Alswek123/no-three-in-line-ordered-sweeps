import NoFillLines

namespace NoFill
open Prellberg.Conic Finset
noncomputable section

variable {m : ℕ} {T S : Finset Point} {w : Point → ℝ} {J E : Finset ℤ}

def incidence (m : ℕ) (S : Finset Point) (w : Point → ℝ) (j : ℤ) :=
  line S w (U m) j + line S w V j

theorem inc_cap (p : Packing m T w) (s : S ⊆ T) (j : ℤ) :
    0 ≤ incidence m S w j ∧ incidence m S w j ≤ 8 := by
  obtain ⟨a,b⟩ := limited_abs p.sum p.pos s j
  obtain ⟨c,d⟩ := limited_abs p.dif p.pos s j
  unfold incidence U V
  constructor <;> linarith only [a,b,c,d]

theorem inc_sum (m : ℕ) (S : Finset Point) (w : Point → ℝ) (J : Finset ℤ) (g : ℤ → ℝ) :
    ∑ j ∈ J, incidence m S w j * g j =
    ∑ p ∈ S, ((if U m p ∈ J then w p * g (U m p) else 0) +
               (if V p ∈ J then w p * g (V p) else 0)) := by
  unfold incidence
  simp only [add_mul,sum_add_distrib,line_sum]

theorem central_cap (p : Packing m T w) (s : S ⊆ T)
    (h : ∀ x ∈ S, U m x ∈ E ∨ V x ∈ E) : ∑ x ∈ S, w x ≤ 8*E.card := by
  calc
    _ ≤ ∑ j ∈ E, incidence m S w j * 1 := by
      rw [inc_sum]
      apply sum_le_sum
      intro x hx
      have v := p.pos x (s hx)
      rcases h x hx with h|h
      · rw [if_pos h]; split <;> linarith
      rw [if_pos h]; split <;> linarith
    _ ≤ ∑ _ ∈ E, (8:ℝ) := sum_le_sum fun i _ => by simpa using (inc_cap p s i).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

def augmented (m : ℕ) (S : Finset Point) (w : Point → ℝ) (E : Finset ℤ) (j : ℤ) :=
  if j ∈ E then (1:ℝ) else incidence m S w j/8

theorem aug_cap (p : Packing m T w) (s : S ⊆ T) (E : Finset ℤ) (j : ℤ) :
    0 ≤ augmented m S w E j ∧ augmented m S w E j ≤ 1 := by
  unfold augmented
  split
  · norm_num
  obtain ⟨a,b⟩ := inc_cap p s j
  constructor <;> linarith only [a,b]

theorem aug_sum (w : Point → ℝ) (h : E ⊆ J)
    (v : ∀ x ∈ S, U m x ∈ J \ E ∧ V x ∈ J \ E) (g : ℤ → ℝ) :
    8*(∑ j ∈ J, augmented m S w E j * g j)=
    (∑ x ∈ S, w x*(g (U m x)+g (V x)))+8*∑ j ∈ E, g j := by
  rw [←sum_sdiff h,mul_add]
  congr 1
  · calc
      _ = ∑ j ∈ J \ E, incidence m S w j * g j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [augmented,if_neg (mem_sdiff.mp hi).2]
        ring
      _ = _ := by
        rw [inc_sum]
        apply sum_congr rfl
        intro x hx
        rw [if_pos (v x hx).1,if_pos (v x hx).2,mul_add]
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun i hi => by rw [augmented,if_pos hi,one_mul]

end
end NoFill
