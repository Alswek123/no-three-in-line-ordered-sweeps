import OctagonTransfer
import ScaleBoard

open Filter Topology
namespace CheckSquare
open Board Prellberg
noncomputable section

theorem alpha_pos (r : Root) : 0 < alpha r := by linarith [(alpha_range r).1]

theorem forward (r : Root) (h : reaches D (alpha r)) : reaches (O (alpha r)) 2 := by
  let z := alpha r
  have hz : 0 < z := alpha_pos r
  apply tendsto_order.mpr
  refine ⟨?_,majorant (fun m => (O_le_F _ m).trans (rowBound m))⟩
  intro a ha
  obtain ⟨y,hy,hy',hay⟩ := choose_scale (b:=2/z) (by positivity) hz
    (show a < z*(2/z) by rw [mul_div_cancel₀ _ hz.ne']; exact ha)
  let t := 1/y-z/2
  have ht : 0 < t := by
    have p := (lt_div_iff₀ hz).mp hy'
    unfold t
    rw [sub_pos,lt_div_iff₀ hy]
    linarith
  let w := 1.46*t
  have hw : 0 < w := by unfold w; positivity
  have e0 := ((sample h hy).const_mul (1+w)).sub
    ((scaled_rate hy).mul_const z) |>.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul 2)
  have e1 : w*a < (1+w)*(alpha r*y) - y*z - 2*0 := by
    change w*a < (1+w)*(z*y) - y*z - 2*0
    linarith only [mul_lt_mul_of_pos_left hay hw]
  filter_upwards [e0.eventually_const_lt e1,room hy' 1,eventually_ge_atTop 1,
    (unbounded hy).eventually (eventually_ge_atTop 1)] with m c size hm hn
  let n := scaled y m
  change 1 ≤ n at hn
  have b : (n:ℝ) ≤ (m:ℝ)*y := scaled_le hy m
  have m0 : 0 < (m:ℝ) := by positivity
  have n0 : 0 < (n:ℝ) := by positivity
  have hl : alpha r/2+t ≤ (m:ℝ)/n := by
    change z/2+(1/y-z/2) ≤ _
    rw [add_sub_cancel,div_le_div_iff₀ hy n0]
    linarith
  have hk : n+1 ≤ ⌊(2*m:ℝ)/z⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [show (2*m:ℝ)/z = (m:ℝ)*(2/z) by ring]
    linarith
  have p := transfer r hn hk ht.le hl
  have q : (n:ℝ)*z + 17/(10*n) ≤ (n:ℝ)*z + 2 := by
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 10*n)]
    linarith [(show (1:ℝ) ≤ n by exact_mod_cast hn)]
  have d : (1+w)*(D n:ℝ)-(n:ℝ)*z-2 ≤ w*(O (alpha r) m:ℝ) := by
    change (D n:ℝ) + w*((D n:ℝ)-O (alpha r) m) ≤ (n:ℝ)*z + 17/(10*n) at p
    linarith only [p,q]
  change w*a < (1+w)*((D n:ℝ)/m)-(n:ℝ)/m*z - 2*(1/(m:ℝ)) at c
  apply lt_of_mul_lt_mul_left _ hw.le
  refine c.trans_le ?_
  have d' := div_le_div_of_nonneg_right d m0.le
  simp only [div_eq_mul_inv] at d' ⊢
  linarith only [d']

theorem ordinary (r : Root) (h : reaches D (alpha r)) : reaches F 2 := by
  refine tendsto_order.mpr ⟨?_,majorant rowBound⟩
  intro a ha
  filter_upwards [(forward r h).eventually_const_lt ha] with m hm
  exact hm.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr (O_le_F _ m))
    (Nat.cast_nonneg _))

end
end CheckSquare
