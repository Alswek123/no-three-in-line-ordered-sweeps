import CircularCut
import Quantized

/-! Outward rational bounds and a one-sided residue test. -/
namespace Board.Profile
noncomputable section
variable {u : Profile} {r : Root}

theorem Exact.target_poly (a : u.Exact r) :
    u.target = -1369*r.t^2/27669-3052*r.t/9223+9255/9223 := by
  unfold target lineQ rawQ base c
  rw [a.hp,a.hh,a.hg,a.hl]
  have h := r.eq
  unfold poly at h
  linear_combination (658*r.t/83007+453/9223)*h

theorem Exact.ranges (a : u.Exact r) :
    0.148083 ≤ u.sep ∧ u.sep ≤ 0.148084 ∧
    1.96313 ≤ u.slope ∧ u.slope ≤ 1.96314 ∧
    0.077445 ≤ u.j ∧ u.notch ≤ 0.031753 ∧ u.target ≤ 0.79642 := by
  obtain ⟨lo,hi⟩ := Short.fine r
  have low := pow_le_pow_left₀ (by norm_num) lo 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ r.t) hi 2
  rw [a.target_poly]
  unfold sep slope j notch
  rw [a.hp,a.hh,a.hg,a.hl]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [lo,hi,low,high]

theorem Exact.frequencies (a : u.Exact r) :
    1.5768233968738084 ≤ alpha r ∧ alpha r ≤ 1.5768233968738085 ∧
    1.3228042594029821 ≤ u.gamma ∧ u.gamma ≤ 1.3228042594029822 := by
  obtain ⟨m,n⟩ := Short.rounded a
  norm_num [Short.M,Short.A,Short.G,abs_le] at m n
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [m.1,m.2,n.1,n.2]

theorem Exact.monotone (a : u.Exact r) {D X Y U : ℝ} (dx : D ≤ X)
    (cut : u.phi (Y-u.slope*D) ≤ u.target*D+U) :
    u.phi (Y-u.slope*X) ≤ u.target*X+U := by
  have l := u.constants.2.2.1
  have h := u.constants.2.2.2.1
  have k : u.back*u.slope ≤ u.target := by
    linarith only [u.target_lower a.narrow,
      mul_le_mul (u.back_high a) h l (by norm_num)]
  rw [show Y-u.slope*X=Y-u.slope*D+-(u.slope*(X-D)) by ring]
  have v := u.left_slope a.bal (neg_nonpos.mpr (mul_nonneg l (sub_nonneg.mpr dx)))
  linarith only [(u.subadd_phi a _ _).trans (add_le_add cut v),
    mul_le_mul_of_nonneg_right k (sub_nonneg.mpr dx)]

end
end Board.Profile

namespace Board.Force
noncomputable section

def short (x : ℝ) := 0.077445*x-x^2
def long (x : ℝ) := 0.077445*x-(x^2+0.031753^2)/2

def Good (L U c : ℝ) : Prop := 0 ≤ L ∧ U ≤ 0.148083 ∧
  ((c < long U ∧ c < long L) ∨
    (c < short L ∧ (U ≤ 0.03 ∨ (c < long U ∧ c < long 0.03))))

theorem long_above {L U c x : ℝ} (lo : c < long L) (hi : c < long U)
    (l : L ≤ x) (h : x ≤ U) : c < long x := by
  unfold long at *
  rcases le_total x 0.077445 with hx|hx
  · linarith only [lo,mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 2*0.077445-x-L by linarith)]
  linarith only [hi,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ U+x-2*0.077445 by linarith)]

theorem fee_above {u : Profile} {r : Root} (a : u.Exact r) {L U c x : ℝ}
    (g : Good L U c) (l : L ≤ x) (h : x ≤ U) : c < u.fee x := by
  obtain ⟨p,_,t⟩ := g
  obtain ⟨_,_,_,_,jl,nu,_⟩ := a.ranges
  have j := mul_le_mul_of_nonneg_right jl (p.trans l)
  have b : long x ≤ u.fee x := by
    apply le_trans _ (le_max_right _ _)
    unfold long Profile.longFee
    linarith only [j,pow_le_pow_left₀ u.notch_pos.le nu 2]
  rcases t with ⟨hi,g⟩|⟨g,k⟩
  · exact (long_above g hi l h).trans_le b
  rcases le_or_gt x 0.03 with v|v
  case inr =>
    rcases k with u₁|⟨hi,k⟩
    · linarith
    exact (long_above k hi v.le h).trans_le b
  apply lt_of_lt_of_le _ (le_max_left _ _)
  unfold short at g
  unfold Profile.shortFee
  linarith only [g,j,mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 0.077445-x-L by linarith)]

end
end Board.Force
