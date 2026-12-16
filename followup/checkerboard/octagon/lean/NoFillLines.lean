import NoFillRigid

namespace NoFill
open Prellberg Prellberg.Conic ContactBoard Finset
noncomputable section

variable {m : ℕ} {T S : Finset Point} {w : Point → ℝ} {f : Point → ℤ}

/-- Mass at an integer level of a projection. -/
def line (T : Finset Point) (w : Point → ℝ) (f : Point → ℤ) (j : ℤ) :=
  ∑ p ∈ T.filter (fun p => f p=j), w p

def limited (T : Finset Point) (w : Point → ℝ) (f : Point → ℤ) : Prop :=
  ∀ j : ℤ, line T w f j ≤ 2

structure Packing (m : ℕ) (T : Finset Point) (w : Point → ℝ) : Prop where
  pos : ∀ p ∈ T, 0 ≤ w p
  col : limited T w Prod.fst
  row : limited T w Prod.snd
  sum : limited T w (a m)
  dif : limited T w b

def U (m : ℕ) (p : Point) := |a m p|
def V (p : Point) := |b p|

theorem packing_unit (m : ℕ) (h : noThree T) : Packing m T (fun _ => 1) := by
  have f (g : Point → ℤ) (l : straight g) : limited T (fun _ => 1) g := by
    intro i
    simp only [line,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast intercept h g l i
  exact ⟨by intros; norm_num,f _ (by intro i j k hj hk; simp [Prellberg.Conic.det,←hj,←hk]),
    f _ (by intro i j k hj hk; simp [Prellberg.Conic.det,←hj,←hk]),
    f _ (four m).1,f _ (four m).2.1⟩

theorem line_sum (J : Finset ℤ) (g : ℤ → ℝ) :
    ∑ j ∈ J, line T w f j * g j =
      ∑ p ∈ T, if f p ∈ J then w p * g (f p) else 0 := by
  classical
  unfold line
  simp only [Finset.sum_mul,Finset.sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  simp

theorem limited_abs (h : limited T w f) (p : ∀ x ∈ T, 0 ≤ w x)
    (s : S ⊆ T) (i : ℤ) : 0 ≤ line S w (fun x => |f x|) i ∧
    line S w (fun x => |f x|) i ≤ 4 := by
  constructor
  · exact sum_nonneg (fun x hx => p x (s (mem_filter.mp hx).1))
  refine le_trans (b := line T w f i + line T w f (-i)) ?_ (by linarith only [h i,h (-i)])
  have z := sum_le_sum_of_subset_of_nonneg (f := w)
    (filter_subset_filter (fun x => |f x|=i) s)
    (fun x hx _ => p x (mem_filter.mp hx).1)
  refine z.trans ?_
  unfold line
  rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have a := p x hx
  rcases le_total 0 (f x) with hf|hf
  · rw [abs_of_nonneg hf]
    split_ifs <;> linarith
  rw [abs_of_nonpos hf]
  split_ifs <;> first | linarith | exfalso;omega

theorem levels_full (J : Finset ℤ) (h : limited T w f) (s : ∀ p ∈ T, f p ∈ J)
    (t : ∑ p ∈ T, w p=2*J.card) (g : ℤ → ℝ) :
    ∑ p ∈ T, w p * g (f p) = 2*∑ i ∈ J, g i := by
  have k : ∀ i ∈ J, line T w f i=2 := by
    apply (sum_eq_sum_iff_of_le (s:=J) (f:=line T w f) (g:=fun _ => 2)
      (fun i _ => h i)).mp
    unfold line
    rw [sum_fiberwise_of_maps_to s w,t,sum_const,nsmul_eq_mul,mul_comm]
  calc
    _ = ∑ j ∈ J, line T w f j*g j := by
      rw [line_sum]
      exact sum_congr rfl fun p hp => by rw [if_pos (s p hp)]
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [k i hi]

end
end NoFill
