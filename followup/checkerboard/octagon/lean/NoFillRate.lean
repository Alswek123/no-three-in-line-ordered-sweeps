import ContactPolygons

namespace NoFill
open Board Board.Profile
noncomputable section

def cubic (x : ℝ) := -1+14*x-20*x^2+4*x^3
def gamma (u : Profile) := u.h/(1-u.p)
structure Rate (z : ℝ) : Prop where
  pos : 0 < z
  small : z < 1/10
  root : cubic z = 0

theorem constants {r : Root} {u : Profile} (h : u.Exact r) :
    Rate (gamma u) ∧ u.g=1-u.p-u.h ∧ alpha r=2*(1-u.p) := by
  have p : 0 < 1-u.p := by linarith only [u.bp.2]
  refine ⟨⟨div_pos (by linarith only [u.bh.1]) p,?_,?_⟩,?_,?_⟩
  · exact (div_lt_iff₀ p).mpr (by linarith only [u.bh.2,u.bp.2])
  · have a := r.eq
    unfold Board.poly at a
    have e : (-1+14*gamma u-20*(gamma u)^2+4*(gamma u)^3)*(1-u.p)^3 =
        -(211*r.t^3+3480*r.t^2+12798*r.t+4698)*8/1203^2*
          (r.t^3+12*r.t^2+24*r.t-18) := by
      unfold gamma
      field_simp
      rw [h.hp,h.hh]
      ring
    unfold cubic
    apply (mul_eq_zero.mp (e.trans (by rw [a,mul_zero]))).resolve_right
    positivity
  · rw [h.hp,h.hh,h.hg]
    ring
  unfold alpha
  rw [h.parameter]
  ring

private theorem mod_test (a b : ZMod 5)
    (h : 14*a*b^2+4*a^3=b^3+20*a^2*b) : a=0 ∧ b=0 := by
  have t : ∀ i j : ZMod 5, 14*i*j^2+4*i^3=j^3+20*i^2*j → i=0 ∧ j=0 := by decide
  exact t _ _ h

theorem never_nat {z : ℝ} (hz : Rate z) (b : ℕ) (hb : 1 ≤ b) (a : ℕ) :
    z*b ≠ (a:ℝ) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b IH =>
    intro eq
    have d : 14*a*b^2+4*a^3=b^3+20*a^2*b := by
      have c := hz.root
      unfold cubic at c
      have f : 14*(a:ℝ)*b^2+4*(a:ℝ)^3=(b:ℝ)^3+20*(a:ℝ)^2*b := by
        rw [← eq]
        linear_combination (b:ℝ)^3*c
      exact_mod_cast f
    have e := congrArg (fun u : ℕ => (u:ZMod 5)) d
    push_cast at e
    obtain ⟨i,j⟩ := mod_test _ _ e
    obtain ⟨x,hx⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd a 5).mp i
    obtain ⟨y,hy⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd b 5).mp j
    refine IH y (by omega) (by omega) x ?_
    rw [hx,hy] at eq
    push_cast at eq
    linarith only [eq]

end
end NoFill
