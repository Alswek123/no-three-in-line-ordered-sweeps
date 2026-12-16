import PairBound
import PairDivide

namespace PairTest
noncomputable section

@[simp] theorem cast_ia (k : Int) : (ia k : ℝ) = |(k:ℝ)| := abs_cast k

theorem div_ceil (d r : Int) (hd : 0 < d) : (r:ℝ) ≤ d*((r/d+1 : Int):ℝ) := by
  have h : r < (r/d+1)*d := (Int.ediv_lt_iff_lt_mul hd).mp (by omega)
  rw [mul_comm]
  exact_mod_cast h.le

variable {x y : Box} {z X Y : ℝ}
theorem abs_z {z : ℝ} (hz : |z| ≤ 1) (a : ℝ) : |a*z| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg a) hz

theorem Holds.low (hy : Holds z y Y) (hz : |z| ≤ 1) :
    (PairTest.low y:ℝ) ≤ |H*Y| := by
  simp only [PairTest.low,Int.cast_sub,cast_ia]
  have h := abs_sub_abs_le_abs_sub (y.a:ℝ) (H*Y)
  have k := abs_sub_le (y.a:ℝ) (center y z) (H*Y)
  rw [abs_sub_comm (center y z),show (y.a:ℝ)-center y z = -(y.b*z) by unfold center;ring,
    abs_neg] at k
  unfold Holds at hy
  linarith only [hy,k,h,abs_z hz (y.b:ℝ)]

theorem Holds.ne (hy : Holds z y Y) (hz : |z| ≤ 1) (hl : 0 < PairTest.low y) : Y ≠ 0 := by
  intro h
  have he := hy.low hz
  rw [h,mul_zero,abs_zero] at he
  exact (not_lt.mpr he) (by exact_mod_cast hl)

theorem Holds.pos (hy : Holds z y Y) (hz : |z| ≤ 1)
    (hl : ia y.b + y.r < y.a) : 0 < Y := by
  apply pos_of_mul_pos_right _ hpos.le
  have h : |(y.b:ℝ)| + y.r < y.a := by
    have k : ((ia y.b + y.r:ℤ):ℝ) < y.a := by exact_mod_cast hl
    simpa only [Int.cast_add,cast_ia] using k
  have k := (abs_le.mp hy).1
  unfold center at k
  linarith only [neg_le_abs ((y.b:ℝ)*z),abs_z hz (y.b:ℝ),h,k]

theorem abs_lin (hz : |z| ≤ 1) (a b : ℝ) : |a+b*z| ≤ |a|+|b| :=
  (abs_add_le _ _).trans (add_le_add le_rfl (abs_z hz b))

theorem abs_quad (hz : |z| ≤ 1) (a b c : ℝ) :
    |a+b*z+c*z^2| ≤ |a|+|b|+|c| := by
  rw [sq,← mul_assoc c]
  exact (abs_add_le _ _).trans (add_le_add (abs_lin hz _ _) ((abs_z hz _).trans (abs_z hz c)))

theorem quotient_bound (hx : Holds z x X) (hy : Holds z y Y) (hz : |z| ≤ 1)
    (u v : Int) :
    |H*(H*X) - H*Y*((u:ℝ)+v*z)| ≤ (remNum x y u v:ℝ) := by
  let q := (u:ℝ)+v*z
  have hx' : |H*(H*X-center x z)| ≤ (H:ℝ)*x.r := by
    rw [abs_mul,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left hx hpos.le
  have hy' : |(H*Y-center y z)*q| ≤ (y.r:ℝ)*(|(u:ℝ)| + |(v:ℝ)|) := by
    rw [abs_mul]
    exact mul_le_mul hy (abs_lin hz _ _) (abs_nonneg _) hy.err
  have he : (H:ℝ)*center x z - center y z *q =
      (H*x.a-y.a*(u:ℝ)) + (H*x.b-y.a*(v:ℝ)-y.b*(u:ℝ))*z + (-(y.b*(v:ℝ)))*z^2 := by
    unfold q center
    ring
  have hd : (H:ℝ)*((H:ℝ)*X)-H*Y*q =
      (H*center x z-center y z*q) + H*(H*X-center x z) + -((H*Y-center y z)*q) := by ring
  change |(H:ℝ)*(H*X)-H*Y*q| ≤ _
  rw [hd,he]
  simp only [remNum,Int.cast_add,Int.cast_sub,Int.cast_mul,cast_ia]
  apply le_trans (abs_add_le _ _)
  rw [abs_neg]
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hx')) hy'
  simpa only [abs_neg] using abs_quad hz ((H:ℝ)*x.a-y.a*(u:ℝ))
    ((H:ℝ)*x.b-y.a*(v:ℝ)-y.b*(u:ℝ)) (-(y.b*(v:ℝ)))

theorem Holds.ratio (hx : Holds z x X) (hy : Holds z y Y) (hz : |z| ≤ 1)
    (hl : 0 < PairTest.low y) : Holds z (PairTest.ratio x y) (X/Y) := by
  let u := (H*x.a)/y.a
  let v := (H*x.b-y.b*u)/y.a
  let q := (u:ℝ)+v*z
  have he : (H:ℝ)*Y*(H*(X/Y)-q) = H*(H*X)-H*Y*q := by
    rw [mul_sub]
    congr 1
    field_simp [hy.ne hz hl]
    ring
  have k := quotient_bound hx hy hz u v
  have h0 : (0:ℝ) < PairTest.low y := by exact_mod_cast hl
  apply le_of_mul_le_mul_left _ h0
  refine le_trans (mul_le_mul_of_nonneg_right (hy.low hz) (abs_nonneg _)) ?_
  change |(H:ℝ)*Y| * |H*(X/Y)-q| ≤ _
  rw [← abs_mul,he]
  exact k.trans (div_ceil _ _ hl)

end
end PairTest
