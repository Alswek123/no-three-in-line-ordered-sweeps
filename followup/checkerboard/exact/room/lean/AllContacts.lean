import Octagons
import Locus

namespace Board.Profile
noncomputable section
variable (u : Profile)

theorem near_middle (nu : u.Tight) (x z w : ℝ) (xz : x ≤ z) (hw : 0 ≤ w)
    (lo : 0.8621 ≤ 1+x-z) (near : |x+z-1-u.p| ≤ 0.1399)
    (bill : u.total x z ≤ u.target+w) :
    ∃ a b : ℝ, u.Locus a b ∧ |a-x|+|b-z| ≤ 1200*w := by
  have lower : 0.002 ≤ x-u.c+u.j := by
    unfold c j
    linarith only [(abs_le.mp near).1,lo,nu.2]
  have upper : 0.002 ≤ u.d-z+u.j := by
    unfold d j
    linarith only [(abs_le.mp near).2,lo,nu.2]
  have a := u.central_price x lower (by linarith only [upper,xz])
  have b := u.central_price z (by linarith only [lower,xz]) upper
  have p := u.linear_contact x z
  unfold total at bill
  have ax := a.2 w hw (by linarith only [bill,p,b.1,u.line_le (x+z-1),u.posQ (1+x-z)])
  have az := b.2 w hw (by linarith only [bill,p,a.1,u.line_le (x+z-1),u.posQ (1+x-z)])
  have t := u.strong_chord nu (x+z-1) w
    (by linarith only [(abs_le.mp near).2,u.bp.2]) hw
    (by linarith only [bill,p,a.1,b.1,u.posQ (1+x-z)])
  obtain ⟨v,y,⟨cv,_,_,yd,ev,vf,_,vy⟩,dx,dz⟩ :=
    repair_rectangle (x := x) (y := z) (a := u.c) (b := u.d) (c := u.c) (d := u.d)
      (e := 1+u.e) (f := 1+u.f) (g := -1) (h := 0)
      (show 0 ≤ 500*w by linarith only [hw]) (show 0 ≤ 100*w by linarith only [hw])
      (by
        refine ⟨u.mid,u.mid,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals try simp only [mid,c,d,e,f]
        all_goals linarith only [u.bh.1])
      ax.1 (by linarith only [ax.2]) az.1 (by linarith only [az.2])
      (by linarith only [t.1]) (by linarith only [t.2]) (by linarith only [hw,lo])
      (by linarith only [hw,xz])
  have d1 : u.d ≤ 1 := by unfold d; linarith only [u.bp.2,u.bh.2]
  have ep : 0 ≤ u.e := by unfold e; linarith only [u.bp.1,u.bh.2]
  exact ⟨v,y,⟨by linarith only [vy],yd.trans d1,by linarith only [ep,ev],
    .inl ⟨cv,yd,by linarith only [ev],by linarith only [vf]⟩⟩,by linarith only [dx,dz]⟩

theorem near_outer (bal : u.balanced) (nu : u.Tight) (x z w : ℝ) (z1 : z ≤ 1)
    (ht : 1 ≤ x+z) (hw : 0 ≤ w) (lo : 1+x-z ≤ 0.8621) (bill : u.total x z ≤ u.target+w) :
    ∃ a b : ℝ, u.Locus a b ∧ |a-x|+|b-z| ≤ 1200*w := by
  have XY : x+z-1 ≤ 1+x-z := by linarith only [z1]
  have p := u.contact x z
  rw [u.balanced_target bal] at p
  have l := u.raw_small nu _ (XY.trans lo)
  have r := u.raw_small nu _ lo
  have m := u.low_left x
  have n := u.low_right z
  unfold total at bill
  obtain ⟨px,xc,dz⟩ := u.outer_bounds x z w hw (by linarith only [bill,p,l,r,n])
    (by linarith only [bill,p,l,r,m])
  have q : u.priceQ (1+x-z) ≤ u.rawQ (1+x-z)+w := by linarith only [bill,p,l,m,n]
  have yf := u.strong_low x (1+x-z) w hw (by linarith only [z1]) px q
  have yg := u.strong_g nu _ _ lo hw q
  have sums : ∃ i j : ℝ, 0 ≤ i ∧ (j = u.e ∨ i = u.f) ∧
      (∃ a b : ℝ, u.p ≤ a ∧ a ≤ u.c ∧ u.d ≤ b ∧ b ≤ 1 ∧ 1+i ≤ a+b ∧
        a+b ≤ 1+j ∧ u.f-1 ≤ a-b ∧ a-b ≤ u.g-1) ∧
      1+i ≤ x+z+500*w ∧ x+z-500*w ≤ 1+j := by
    rcases u.strong_bands (x+z-1) w hw (by linarith only [bill,p,r,m,n]) with h|h
    · refine ⟨0,u.e,le_rfl,.inl rfl,⟨u.p,1-u.p,le_rfl,?_,?_,?_,?_,?_,?_,?_⟩,
        by linarith only [ht,hw],by linarith only [h,hw]⟩
      all_goals try simp only [c,d,e,f]
      all_goals linarith only [u.bp.1,u.bp.2,u.bh.1,u.bh.2,u.bg.1]
    refine ⟨u.f,u.g,?_,.inr rfl,⟨u.f,1,?_,?_,?_,le_rfl,?_,?_,?_,?_⟩,
      by linarith only [h,hw],by linarith only [XY,yg]⟩
    all_goals try simp only [c,d,f]
    all_goals linarith only [u.bp.1,u.bp.2,u.bh.1,u.bh.2,u.bg.1]
  obtain ⟨i,j,ip,ij,wit,s,t⟩ := sums
  obtain ⟨a,b,⟨pa,ac,db,b1,ab,ba,ay,by'⟩,dx,dz⟩ :=
    repair_rectangle (x := x) (y := z)
      (show 0 ≤ 20*w by linarith only [hw]) (show 0 ≤ 500*w by linarith only [hw])
      wit px (by linarith only [xc]) dz (by linarith only [z1,hw]) s t
      (by linarith only [yf,hw]) (by linarith only [yg])
  refine ⟨a,b,⟨ac.trans (u.cd.trans db),b1,by linarith only [ip,ab],
    .inr ⟨pa,ac,db,?_,by linarith only [ay],by linarith only [by']⟩⟩,by linarith only [dx,dz,hw]⟩
  rcases ij with h|h
  · exact .inl (by linarith only [ba,h])
  exact .inr (by linarith only [ab,h])

/-- Both directions include every boundary point. -/
theorem close_to_contact (bal : u.balanced) (nu : u.Tight) (x z w : ℝ)
    (xz : x ≤ z) (z1 : z ≤ 1) (ht : 1 ≤ x+z) (bill : u.total x z ≤ u.target+w) :
    ∃ a b : ℝ, u.Locus a b ∧ |a-x|+|b-z| ≤ 1200*w := by
  have hw : 0 ≤ w := by unfold total at bill; linarith only [u.cover bal x z xz z1,bill]
  rcases le_total (1+x-z) 0.8621 with lo|hi
  · exact u.near_outer bal nu x z w z1 ht hw lo bill
  rcases le_total |x+z-1-u.p| 0.1399 with near|far
  · exact u.near_middle nu x z w xz hw hi near bill
  have a := u.far_center bal nu x z w xz z1 hi far bill
  rw [abs_sub_comm x _,abs_sub_comm z _] at a
  exact ⟨u.mid,u.mid,u.at_mid,by linarith only [a,hw]⟩

theorem all_contacts (bal : u.balanced) (nu : u.Tight) {x z : ℝ}
    (xz : x ≤ z) (z1 : z ≤ 1) (ht : 1 ≤ x+z) :
    u.total x z = u.target ↔ u.Locus x z := by
  refine ⟨fun h => ?_,u.at_locus bal _ _⟩
  obtain ⟨a,b,l,p⟩ := u.close_to_contact bal nu x z 0 xz z1 ht (by rw [h,add_zero])
  have e : a = x := sub_eq_zero.mp (abs_eq_zero.mp
    (by linarith only [p,abs_nonneg (a-x),abs_nonneg (b-z)]))
  have f : b = z := sub_eq_zero.mp (abs_eq_zero.mp
    (by linarith only [p,abs_nonneg (a-x),abs_nonneg (b-z)]))
  exact e ▸ f ▸ l

end
end Board.Profile
