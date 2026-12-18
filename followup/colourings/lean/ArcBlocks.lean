import ArcMesh
import ArcTotient

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

noncomputable section

def block (x u : ℝ) (m : ℕ) : ℝ :=
  u * ∑ j ∈ Icc 1 m, f (x-(j:ℝ)*u) * ((∑ k ∈ Ico 1 j, f (x-(k:ℝ)*u))/(j:ℝ))

theorem block_cap {x u : ℝ} (hu : 0 < u) (hi : x ≤ 1)
    {m : ℕ} (fit : (m:ℝ)*u ≤ x) :
    block x u m ≤ J x/2 + 12*u := by
  have c : Continuous (fun t => f (x-t)*G x t) := by unfold G B Cc f; fun_prop
  have h := mesh_cap _ c hu (show (0:ℝ) ≤ 8 by norm_num) hi
    (fun _ _ lo ab hh => kernel_one_sided lo ab hh hi)
    (fun _ lo hh => mul_nonneg (shifted_range lo hh hi).1 (average_range lo hh hi).1)
    m fit
  rw [outer] at h
  have each : ∀ j ∈ Icc 1 m, f (x-(j:ℝ)*u) * ((∑ k ∈ Ico 1 j, f (x-(k:ℝ)*u))/(j:ℝ)) ≤
      f (x-(j:ℝ)*u)*G x ((j:ℝ)*u) + 4*u := by
    intro j hj
    obtain ⟨jp,jm⟩ := mem_Icc.mp hj
    have fit' : (j:ℝ)*u ≤ x := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast jm : (j:ℝ) ≤ m) hu.le).trans fit
    have ir := inner_mesh hu hi jp fit'
    have b := shifted_range (by positivity) fit' hi
    linarith only [mul_le_mul_of_nonneg_left ir b.1,mul_le_mul_of_nonneg_right b.2 hu.le]
  have a := mul_le_mul_of_nonneg_left (sum_le_sum each) hu.le
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc, Nat.add_sub_cancel] at a
  unfold block
  linarith only [a,h,mul_le_mul_of_nonneg_right (fit.trans hi) hu.le]

def gridSum (x : ℝ) (n X : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n, weight d * block x ((d:ℝ)/n) (X/d)

theorem block_sum {x : ℝ} (hi : x ≤ 1)
    {n X : ℕ} (pos : 0 < n) (up : (X:ℝ)/n ≤ x) :
    gridSum x n X ≤ tot n * (J x/2) + 12 := by
  have pn : (0:ℝ) < n := by positivity
  have each : ∀ d ∈ Icc 1 n, weight d * block x ((d:ℝ)/n) (X/d) ≤
      weight d * (J x/2) + 12/n := by
    intro d hd
    have pd : 0 < d := (mem_Icc.mp hd).1
    have pr : (0:ℝ) < d := by positivity
    have step : 0 < (d:ℝ)/n := by positivity
    have fit : ((X/d:ℕ):ℝ)*((d:ℝ)/n) ≤ x := by
      rw [←mul_div_assoc]
      exact le_trans (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.div_mul_le_self X d) pn.le) up
    have w : 0 ≤ weight d := by unfold weight; positivity
    have le := mul_le_mul_of_nonneg_left (block_cap step hi fit) w
    rw [mul_add] at le
    apply le.trans
    apply add_le_add le_rfl
    have r : ((d.totient:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    unfold weight
    field_simp
    rw [div_le_div_iff₀ (by positivity) pn]
    linarith only [mul_le_mul_of_nonneg_right r (mul_nonneg pr.le pn.le)]
  have a := sum_le_sum each
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    ←sum_mul] at a
  rw [show (n:ℝ)*(12/n) = 12 by field_simp] at a
  exact a

end
end ArcColour
