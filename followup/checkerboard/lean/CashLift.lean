import Cash
import Dual

namespace Board.Cash
noncomputable section

def model : Profile :=
  ⟨0.21158830156310,0.06350478436770,0.72490691406920,0.79554446391871,
    by norm_num,by norm_num,by norm_num,by norm_num⟩

def scale (n : ℤ) : ℝ := 2*((B:ℝ)*n)^2

theorem scale_pos {n : ℤ} (hn : 0 < n) : 0 < scale n := by unfold scale B; positivity

theorem threshold_pos : 0 < threshold := by decide

theorem level (n : ℤ) :
    (threshold:ℝ)*n*n = scale n*model.target ∧
      (threshold:ℝ)*n*n ≤ scale n*model.targetQ := by
  norm_num [scale,B,threshold,model,Profile.targetQ,Profile.target,Profile.base,
    Profile.c,Profile.lineQ,Profile.rawQ]
  constructor
  · ring
  · linarith only [sq_nonneg (n:ℝ)]

theorem Xscaled (v : ℤ) {n : ℤ} (hn : 0 < n) :
    ((n:ℝ)-|v|)*(B:ℝ) = (B:ℝ)*n*(1-|(v:ℝ)/n|) := by
  have np : 0 < (n:ℝ) := by positivity
  rw [abs_div,abs_of_pos np]
  push_cast
  field_simp
  ring

theorem diagonal_eval (v : ℤ) {n : ℤ} (hn : 0 < n) :
    (diagonal n v:ℝ) = scale n*model.priceP (1-|(v:ℝ)/n|) := by
  have p : 0 < (B:ℝ)*n := by unfold B; positivity
  let x := 1-|(v:ℝ)/n|
  let r := (B:ℝ)*n
  have C : r*x-c*n = r*(x-model.c) := by
    norm_num [r,B,c,model,Profile.c]
    ring
  have D : (d:ℝ)*n-r*x = r*(model.d-x) := by
    norm_num [r,B,d,model,Profile.d]
    ring
  have Y : ((n:ℝ)-|(v:ℝ)|)*B=r*x := by simpa [r,x] using Xscaled v hn
  unfold diagonal
  push_cast
  rw [Y,C,D]
  have sub (z : ℝ) : min (r*z) 0=r*min z 0 := by
    rw [mul_min_of_nonneg _ _ p.le,mul_zero]
  rw [sub,sub]
  change 2*max 0 _ = (2*r^2)*model.priceP x
  rw [mul_assoc (2:ℝ) (r^2),Profile.priceP,mul_max_of_nonneg _ _ (sq_nonneg r),mul_zero]
  congr 2
  norm_num [r,B,j,l,Board.Cash.p,base,model,Profile.lineP,Profile.base,Profile.c,Profile.j]
  ring

theorem axis_eval (v : ℤ) {n : ℤ} (hn : 0 < n) :
    (axis n v:ℝ) = scale n*model.priceQ (1-|(v:ℝ)/n|) := by
  let x := 1-|(v:ℝ)/n|
  let r := (B:ℝ)*n
  have hr : 0 < r := by unfold r B; positivity
  have Y : ((n:ℝ)-|(v:ℝ)|)*B=r*x := by simpa [r,x] using Xscaled v hn
  have z : min (r*x-l*n) 0 = r*(min x model.l-model.l) := by
    have t : r*x-l*n=r*(x-model.l) := by norm_num [r,B,l,model]; ring
    rw [t, mul_sub r (min _ _),mul_min_of_nonneg _ _ hr.le, mul_sub, ← min_sub_sub_right,sub_self]
  unfold axis
  push_cast
  rw [Y,z]
  change _ = scale n*model.priceQ x
  rw [Profile.priceQ,mul_max_of_nonneg _ _ (scale_pos hn).le,
    mul_max_of_nonneg _ _ (scale_pos hn).le,mul_zero]
  congr 1
  · congr 1
    norm_num [r,scale,B,p,l,raw,model,Profile.lineQ,Profile.rawQ]
    ring
  · norm_num [r,scale,B,l,g,model,Profile.rawQ]
    ring

end
end Board.Cash
