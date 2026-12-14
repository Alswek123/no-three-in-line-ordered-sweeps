import Square
open intervalIntegral
namespace Board
noncomputable section

/- Sorting fixes the coordinates for all prices at once. -/
def SortedFees (a b : ℝ) : Prop :=
  ∃ x z : ℝ, x ≤ z ∧ z ≤ 1 ∧ 1 ≤ x+z ∧ ∀ P Q : ℝ → ℝ,
    expandFee Q a+expandFee Q b+expandFee P ((a+b)/2)+expandFee P ((a-b)/2) =
      P x+P z+Q (x+z-1)+Q (1+x-z)

theorem sort_fees (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : SortedFees a b := by
  have sorted (u v : ℝ) (hu : u ≤ 1) (huv : v ≤ u) (hv : 0 ≤ v) : SortedFees u v := by
    refine ⟨1-(u+v)/2,1-(u-v)/2,by linarith,by linarith,by linarith,?_⟩
    intro P Q
    unfold expandFee
    rw [abs_of_nonneg (hv.trans huv),abs_of_nonneg hv,
      abs_of_nonneg (show 0 ≤ (u+v)/2 by linarith),
      abs_of_nonneg (show 0 ≤ (u-v)/2 by linarith)]
    ring
  have flip (F : ℝ → ℝ) (s : ℝ) : expandFee F (-s) = expandFee F s := by simp [expandFee]
  have nn (u v : ℝ) (hu : u ≤ 1) (hv : v ≤ 1) (pu : 0 ≤ u) (pv : 0 ≤ v) : SortedFees u v := by
    rcases le_total v u with h|h
    · exact sorted u v hu h pv
    obtain ⟨x,z,hx,hz,he,h⟩ := sorted v u hv h pu
    refine ⟨x,z,hx,hz,he,fun P Q => ?_⟩
    rw [show (u-v)/2 = -((v-u)/2) by ring,flip,add_comm u v,add_comm (expandFee Q u),h]
  obtain ⟨x,z,hx,hz,he,h⟩ := nn |a| |b| ha hb (abs_nonneg a) (abs_nonneg b)
  refine ⟨x,z,hx,hz,he,fun P Q => ?_⟩
  rw [← h]
  rcases le_total 0 a with r|r <;> rcases le_total 0 b with s|s
  · rw [abs_of_nonneg r,abs_of_nonneg s]
  · rw [abs_of_nonneg r,abs_of_nonpos s,flip,
      show (a+ -b)/2 = (a-b)/2 by ring,show (a- -b)/2 = (a+b)/2 by ring]
    ring
  · rw [abs_of_nonpos r,abs_of_nonneg s,flip,
      show (-a+b)/2 = -((a-b)/2) by ring,flip,
      show (-a-b)/2 = -((a+b)/2) by ring,flip]
    ring
  · rw [abs_of_nonpos r,abs_of_nonpos s,flip,flip,
      show (-a+ -b)/2 = -((a+b)/2) by ring,flip,
      show (-a- -b)/2 = -((a-b)/2) by ring,flip]

theorem expand_cover {P Q : ℝ → ℝ} (h : Covers P Q) :
    SquareCover (expandFee Q) (expandFee Q) (expandFee P) (expandFee P) := by
  intro a b ha hb
  obtain ⟨x,z,hx,hz,he,H⟩ := sort_fees a b ha hb
  rw [H]
  exact h _ _ hx hz he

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
