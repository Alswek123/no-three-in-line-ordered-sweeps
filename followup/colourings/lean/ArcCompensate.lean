import ArcLaw

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

noncomputable section

variable {Ω : Type} [Fintype Ω] (P : Law Ω)

def cond (z d x : ℝ) := x * (z/d)
def kept (z d x : ℝ) (A : Ω → ℝ) (i : Ω) := (z-A i)/(d-x)
def jump (z d x : ℝ) (A : Ω → ℝ) (i : Ω) := kept z d x A i - z/d

omit [Fintype Ω] in
lemma jump_eq {d x : ℝ} (z : ℝ) (A : Ω → ℝ) (i : Ω) (hd : 0 < d) (hc : x < d) :
    jump z d x A i = (cond z d x - A i)/(d-x) := by
  have r : d-x ≠ 0 := by linarith
  unfold jump kept cond
  field_simp
  ring

theorem jump_zero {d x z : ℝ} (A : Ω → ℝ) (hd : 0 < d) (hc : x < d)
    (q : mean P A = cond z d x) : mean P (jump z d x A) = 0 := by
  rw [show jump z d x A = fun i => (cond z d x - A i)/(d-x) by
    funext i; exact jump_eq z A i hd hc]
  rw [mean_div,mean_sub,mean_const,q,sub_self,zero_div]

theorem jump_small {d x z : ℝ} (A : Ω → ℝ) (hd : 0 < d) (hc : x < d)
    (pa : ∀ i, 0 ≤ A i) (q : mean P A = cond z d x) :
    mean P (fun i => |jump z d x A i|) ≤ 2*cond z d x/(d-x) := by
  have nz : 0 ≤ cond z d x := by
    rw [←q,mean];exact sum_nonneg fun i _ => mul_nonneg (P.pos i) (pa i)
  have h (i : Ω) : |jump z d x A i| ≤ (cond z d x + A i)/(d-x) := by
    rw [jump_eq z A i hd hc,abs_div,abs_of_pos (sub_pos.mpr hc)]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hc.le)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg nz,abs_of_nonneg (pa i)])
  apply (mean_mono P h).trans
  rw [mean_div,mean_add,mean_const,q,two_mul]

lemma centered (A B : Ω → ℝ) :
    mean P (fun i => (mean P A - A i)*(mean P B - B i)) =
      mean P (fun i => A i*B i) - mean P A*mean P B := by
  simp_rw [sub_mul,mul_sub,mean_sub,mean_const,mean_mul,mean_mul_right]
  ring

theorem pair_drift {d e x y z w : ℝ} (A B : Ω → ℝ)
    (hd : 0 < d) (he : 0 < e) (hc : x < d) (hf : y < e)
    (q : mean P A = cond z d x) (r : mean P B = cond w e y) :
    mean P (fun i => kept z d x A i * kept w e y B i - (z/d)*(w/e)) =
    (mean P (fun i => A i*B i)-cond z d x * cond w e y)/((d-x)*(e-y)) := by
  have rewrite_jump : (fun i => kept z d x A i * kept w e y B i - (z/d)*(w/e)) =
      fun i => jump z d x A i * jump w e y B i +
        z/d * jump w e y B i + w/e * jump z d x A i := by
    funext i; unfold jump; ring
  rw [rewrite_jump,mean_add,mean_add,mean_mul,mean_mul,
    jump_zero P A hd hc q,jump_zero P B he hf r,mul_zero,mul_zero,add_zero,add_zero]
  have g : (fun i => jump z d x A i * jump w e y B i) =
      fun i => ((mean P A - A i)*(mean P B - B i))/((d-x)*(e-y)) := by
    funext i; rw [jump_eq z A i hd hc,jump_eq w B i he hf,div_mul_div_comm,q,r]
  rw [g,mean_div,centered,q,r]

end
end ArcColour
