import ArcIntegral

namespace ArcColour
open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 5000

open MeasureTheory
noncomputable section

def cum (y : ℝ) : ℝ :=
    (19683/1372)*y^2/2 + (6561/392)*y^3/3 +
    (-1125/14)*y^4/4 + (-14545/1176)*y^5/5 +
    (1165/6)*y^6/6 + (-1263/10)*y^7/7 +
    (-32416/245)*y^8/8 + (7922/35)*y^9/9 +
    (-2552/21)*y^10/10 + (2552/105)*y^11/11

lemma cum_diff (x : ℝ) : HasDerivAt cum (f x * J x) x := by
  have u : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' _
  have a1 := ((u.pow 2).const_mul (19683/1372)).div_const 2
  have a2 := a1.add (((u.pow 3).const_mul (6561/392)).div_const 3)
  have a3 := a2.add (((u.pow 4).const_mul (-1125/14)).div_const 4)
  have a4 := a3.add (((u.pow 5).const_mul (-14545/1176)).div_const 5)
  have a5 := a4.add (((u.pow 6).const_mul (1165/6)).div_const 6)
  have a6 := a5.add (((u.pow 7).const_mul (-1263/10)).div_const 7)
  have a7 := a6.add (((u.pow 8).const_mul (-32416/245)).div_const 8)
  have a8 := a7.add (((u.pow 9).const_mul (7922/35)).div_const 9)
  have a9 := a8.add (((u.pow 10).const_mul (-2552/21)).div_const 10)
  have a10 := a9.add (((u.pow 11).const_mul (2552/105)).div_const 11)
  convert a10 using 1
  unfold f J
  norm_num
  ring

theorem charge_integral : (∫ x in (0:ℝ)..1, f x * J x) = 19603/6174 := by
  have c : Continuous fun x => f x * J x := by unfold f J; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => cum_diff x) (c.intervalIntegrable _ _)]
  norm_num [cum]

def charged : ℝ :=
  (61/100)*(2001/2000)^2*(7/10)/2 * (∫ x in (0:ℝ)..1, f x*J x)

theorem charged_exact : charged = 531990703087 / 784000000000 := by
  unfold charged
  rw [charge_integral]
  norm_num

theorem count_margin : 32/100 < 1 - charged := by
  rw [charged_exact]
  norm_num

end
end ArcColour
