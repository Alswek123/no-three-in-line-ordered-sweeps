import PairCheck
import PairSolve

/-! Sound enclosures for affine forms with one shared parameter z. -/
namespace PairTest
noncomputable section

theorem ppos : 0 < (P:ℝ) := by norm_num [P]
theorem hpos : 0 < (H:ℝ) := by norm_num [H,P]

def center (x : Box) (z : ℝ) := (x.a:ℝ) + x.b * z
def Holds (z : ℝ) (x : Box) (v : ℝ) : Prop := |H*v-center x z| ≤ (x.r:ℝ)

variable {z v u : ℝ} {x y : Box}
theorem holds_zero (z : ℝ) : Holds z (box 0) 0 := by simp [Holds,box,center]
theorem holds_one (z : ℝ) : Holds z (box H) 1 := by simp [Holds,box,center]

theorem Holds.plus (hx : Holds z x v) (hy : Holds z y u) :
    Holds z (PairTest.plus x y) (v+u) := by
  unfold Holds center at hx hy ⊢
  simp only [PairTest.plus,Int.cast_add]
  rw [show (H:ℝ)*(v+u)-(↑x.a+↑y.a+(↑x.b+↑y.b)*z) =
    ((H:ℝ)*v-(↑x.a+↑x.b*z))+((H:ℝ)*u-(↑y.a+↑y.b*z)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Holds.neg (hx : Holds z x v) : Holds z (PairTest.neg x) (-v) := by
  unfold Holds center at hx ⊢
  simp only [PairTest.neg,Int.cast_neg]
  rw [show (H:ℝ)*(-v)-(-↑x.a+-↑x.b*z) = -((H:ℝ)*v-(↑x.a+↑x.b*z)) by ring,abs_neg]
  exact hx

theorem Holds.minus (hx : Holds z x v) (hy : Holds z y u) :
    Holds z (PairTest.minus x y) (v-u) := by
  simpa only [sub_eq_add_neg,PairTest.minus] using hx.plus hy.neg

@[simp] theorem abs_cast (k : ℤ) : ((k.natAbs:ℤ):ℝ) = |(k:ℝ)| := by
  rw [Int.natCast_natAbs,Int.cast_abs]

theorem Holds.times (hx : Holds z x v) (k : Int) :
    Holds z (PairTest.times k x) (k*v) := by
  unfold Holds center at hx ⊢
  simp only [PairTest.times,Int.cast_mul,abs_cast]
  rw [show (H:ℝ)*(k*v)-(↑k*↑x.a+↑k*↑x.b*z) = k*((H:ℝ)*v-(↑x.a+↑x.b*z)) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem Holds.mag (hx : Holds z x v) (hz : |z| ≤ 1) :
    (H:ℝ)*|v| ≤ (PairTest.mag x:ℝ) := by
  unfold Holds center at hx
  simp only [PairTest.mag,Int.cast_add,abs_cast]
  rw [← abs_of_pos hpos, ← abs_mul]
  have h₀ := abs_add_le (H*v-((x.a:ℝ)+x.b*z)) ((x.a:ℝ)+x.b*z)
  rw [sub_add_cancel] at h₀
  have h₁ := abs_add_le (x.a:ℝ) (x.b*z)
  rw [abs_mul] at h₁
  linarith only [h₀,h₁,hx,mul_le_mul_of_nonneg_left hz (abs_nonneg (x.b:ℝ))]

theorem Holds.err (hx : Holds z x v) : 0 ≤ (x.r:ℝ) :=
  le_trans (abs_nonneg _) hx

theorem holds_diag (i j : ℕ) (z : ℝ) :
    Holds z (box (diag i j)) (if i=j then (P:ℝ) else 0) := by
  by_cases h : i=j <;> simp [Holds,box,center,diag,h]

end
end PairTest
