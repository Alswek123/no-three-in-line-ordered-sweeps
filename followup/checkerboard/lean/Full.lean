import Square
open intervalIntegral
namespace Board
noncomputable section

theorem expand_cover {P Q : ℝ → ℝ} (h : Covers P Q) :
    SquareCover (expandFee Q) (expandFee Q) (expandFee P) (expandFee P) := by
  have sorted (u v : ℝ) (hu : u ≤ 1) (huv : v ≤ u) (hv : 0 ≤ v) :
      1 ≤ expandFee Q u + expandFee Q v + expandFee P ((u+v)/2) + expandFee P ((u-v)/2) := by
    have b := h (1-(u+v)/2) (1-(u-v)/2) (by linarith) (by linarith) (by linarith)
    unfold expandFee
    rw [abs_of_nonneg (hv.trans huv),abs_of_nonneg hv,
      abs_of_nonneg (show 0 ≤ (u+v)/2 by linarith),
      abs_of_nonneg (show 0 ≤ (u-v)/2 by linarith)]
    ring_nf at b ⊢
    linarith only [b]
  have flip (F : ℝ → ℝ) (s : ℝ) : expandFee F (-s) = expandFee F s := by simp [expandFee]
  have nn (u v : ℝ) (hu : u ≤ 1) (hv : v ≤ 1) (pu : 0 ≤ u) (pv : 0 ≤ v) :
      1 ≤ expandFee Q u + expandFee Q v + expandFee P ((u+v)/2) + expandFee P ((u-v)/2) := by
    rcases le_total v u with a|a
    · exact sorted u v hu a pv
    rw [show (u-v)/2 = -((v-u)/2) by ring,flip,add_comm u v,add_comm (expandFee Q u)]
    exact sorted v u hv a pu
  intro u v hu hv
  obtain ⟨u₁,u₂⟩ := abs_le.mp hu
  obtain ⟨v₁,v₂⟩ := abs_le.mp hv
  rcases le_total 0 u with a|a <;> rcases le_total 0 v with b|b
  · exact nn u v u₂ v₂ a b
  · have t := nn u (-v) u₂ (by linarith) a (by linarith)
    rw [flip,show (u+ -v)/2 = (u-v)/2 by ring,show (u- -v)/2 = (u+v)/2 by ring] at t
    linarith only [t]
  · have t := nn (-u) v (by linarith) v₂ (by linarith) b
    rw [flip,show (-u+v)/2 = -((u-v)/2) by ring,flip,
      show (-u-v)/2 = -((u+v)/2) by ring,flip] at t
    linarith only [t]
  · have t := nn (-u) (-v) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [flip,flip,show (-u+ -v)/2 = -((u+v)/2) by ring,flip,
      show (-u- -v)/2 = -((u-v)/2) by ring,flip] at t
    exact t

theorem expand_valid {P : ℝ → ℝ} (hp : Continuous P)
    (pp : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ P t) : ValidPrice (expandFee P) := by
  refine ⟨by unfold expandFee; fun_prop,fun t ht => pp _ ⟨sub_nonneg.mpr ht,?_⟩⟩
  linarith [abs_nonneg t]

theorem expand_cost {P : ℝ → ℝ} (hp : Continuous P) :
    toll (expandFee P) = 2 * prim P 1 := by
  have h : Continuous (expandFee P) := by unfold expandFee; fun_prop
  have eq : prim (folded (expandFee P) (expandFee P)) 1 = prim P 1 := by
    unfold prim
    apply integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    unfold folded expandFee
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonneg (sub_nonneg.mpr ht.2),
        show 1- -(t-1) = t by ring, sub_sub_cancel]
    ring
  linarith only [fold_cost h h,eq]

def squareCosts : Set ℝ :=
  {v | ∃ A B C D : ℝ → ℝ, ValidPrice A ∧ ValidPrice B ∧ ValidPrice C ∧ ValidPrice D ∧
    SquareCover A B C D ∧ toll A + toll B + toll C + toll D = v}

/-- Unrestricted continuous prices for the four projections of the full square. -/
theorem square_optimum :
    ∃ z : ℝ, 401*z^3-1744*z^2+2240*z-768=0 ∧
      1.5768233968738 < z ∧ z < 1.5768233968739 ∧ IsLeast squareCosts z := by
  obtain ⟨r⟩ := rootExists
  refine ⟨alpha r,alpha_cubic r,(alpha_range r).1,(alpha_range r).2,?_,?_⟩
  · obtain ⟨P,Q,⟨hp,hq,pp,pq,h⟩,price⟩ := attain r
    have p := expand_valid hp pp
    have q := expand_valid hq pq
    refine ⟨expandFee Q,expandFee Q,expandFee P,expandFee P,q,q,p,p,expand_cover h,?_⟩
    unfold expense at price
    linarith only [expand_cost hp,expand_cost hq,price]
  · rintro _ ⟨A,B,C,D,a,b,c,d,h,rfl⟩
    exact square_lower r a b c d h

#print axioms Board.square_optimum
end
end Board
