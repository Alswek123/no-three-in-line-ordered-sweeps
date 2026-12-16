import AllContacts
import Full

namespace Board.Profile
noncomputable section
variable (u : Profile)

/-- Room uses the diamond |R|+|S| ≤ 1.  The square has coordinates R+S, R-S. -/
def first (R S : ℝ) := 1-max |R| |S|
def last (R S : ℝ) := 1-min |R| |S|
def contacts (R S : ℝ) : Prop := u.Locus (first R S) (last R S)

def A := expandFee (fun x => u.priceQ x/u.target)
def D := expandFee (fun x => u.priceP x/u.target)
def bill (R S : ℝ) := u.A (R+S) + u.A (R-S) + u.D R + u.D S

theorem fold_diamond {R S : ℝ} (h : |R|+|S| ≤ 1) :
    first R S ≤ last R S ∧ last R S ≤ 1 ∧ 1 ≤ first R S + last R S := by
  unfold first last
  have a : min |R| |S| ≤ max |R| |S| := min_le_max
  have b := le_min (abs_nonneg R) (abs_nonneg S)
  have c := max_add_min |R| |S|
  exact ⟨by linarith,by linarith,by linarith⟩

theorem bill_fold (R S : ℝ) : u.bill R S = u.total (first R S) (last R S) / u.target := by
  have sorted (x y : ℝ) (h : |y| ≤ |x|) :
      u.bill x y = u.total (first x y) (last x y)/u.target := by
    unfold bill A D expandFee total first last
    rw [max_eq_left h,min_eq_right h]
    have forms :
        (|x+y| = |x|+|y| ∧ |x-y| = |x|-|y|) ∨
        (|x-y| = |x|+|y| ∧ |x+y| = |x|-|y|) := by
      rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
      · rw [abs_of_nonneg hx,abs_of_nonneg hy] at h ⊢
        exact .inl ⟨abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)⟩
      · rw [abs_of_nonneg hx,abs_of_nonpos hy] at h ⊢
        exact .inr ⟨by rw [abs_of_nonneg (by linarith : 0 ≤ x-y)]; ring,
          by rw [abs_of_nonneg (by linarith : 0 ≤ x+y)]; ring⟩
      · rw [abs_of_nonpos hx,abs_of_nonneg hy] at h ⊢
        exact .inr ⟨by rw [abs_of_nonpos (by linarith : x-y ≤ 0)]; ring,
          by rw [abs_of_nonpos (by linarith : x+y ≤ 0)]; ring⟩
      rw [abs_of_nonpos hx,abs_of_nonpos hy] at h ⊢
      exact .inl ⟨by rw [abs_of_nonpos (by linarith : x+y ≤ 0)]; ring,
        by rw [abs_of_nonpos (by linarith : x-y ≤ 0)]; ring⟩
    rw [show 1-|x|+(1-|y|)-1 = 1-(|x|+|y|) by ring,
      show 1+(1-|x|)-(1-|y|) = 1-(|x|-|y|) by ring]
    rcases forms with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> ring
  rcases le_total |S| |R| with a|a
  · exact sorted R S a
  have e : u.bill R S = u.bill S R := by
    unfold bill A D expandFee
    rw [abs_sub_comm R S,add_comm R S]
    ring
  rw [e,sorted S R a]
  simp only [first,last,max_comm |R| |S|,min_comm |R| |S|]

private def orient (t v : ℝ) := if t < 0 then -v else v
private theorem orient_law (t v : ℝ) (h : 0 ≤ v) :
    |orient t v| = v ∧ |orient t v - t| = |v - (|t|)| := by
  unfold orient
  split
  · rename_i a
    rw [abs_neg,abs_of_nonneg h,abs_of_neg a,show -v-t = -(v- -t) by ring,abs_neg]
    exact ⟨rfl,rfl⟩
  rename_i a
  rw [abs_of_nonneg h,abs_of_nonneg (not_lt.mp a)]
  exact ⟨rfl,rfl⟩

theorem lift_contact (R S x z : ℝ) (h : u.Locus x z) :
    ∃ r s : ℝ, |r|+|s| ≤ 1 ∧ u.contacts r s ∧
      |r-R|+|s-S| = |x-first R S|+|z-last R S| := by
  have lift (a b : ℝ) (k : |b| ≤ |a|) :
      ∃ r s : ℝ, |r|+|s| ≤ 1 ∧ u.contacts r s ∧
      |r-a|+|s-b| = |x-first a b|+|z-last a b| := by
    have f := h.1
    have g := h.2.1
    have t := h.2.2.1
    obtain ⟨p,q⟩ := orient_law a (1-x) (by linarith)
    obtain ⟨v,w⟩ := orient_law b (1-z) (by linarith)
    refine ⟨orient a (1-x),orient b (1-z),by rw [p,v];linarith,?_,?_⟩
    · unfold contacts first last
      rw [p,v,max_eq_left (by linarith),min_eq_right (by linarith),sub_sub_cancel,sub_sub_cancel]
      exact h
    unfold first last
    rw [q,w,max_eq_left k,min_eq_right k,show 1-x-|a| = -(x-(1-|a|)) by ring,
      show 1-z-|b| = -(z-(1-|b|)) by ring,abs_neg,abs_neg]
  rcases le_total |S| |R| with a|a
  · exact lift R S a
  obtain ⟨s,r,t,k,d⟩ := lift S R a
  refine ⟨r,s,by linarith only [t],?_,?_⟩
  · simpa only [contacts,first,last,max_comm |r| |s|,min_comm |r| |s|] using k
  rw [add_comm _ |s-S|,d]
  simp only [first,last,max_comm |R| |S|,min_comm |R| |S|]

theorem target_bound (bal : u.balanced) (nu : u.Tight) : u.target ≤ 5/6 := by
  have r : u.target = 2*(1-u.p)^2-3*(1-u.l)*(1-u.p) + (1-u.g)*(1+u.g-2*u.l) := by
    rw [← u.balanced_target bal,← u.contact 1 1]
    unfold leftP rightP lineP base c d j rawQ
    ring
  have t := pow_le_pow_left₀ (show 0 ≤ 1-u.p by linarith only [u.bp.2])
    (show 1-u.p ≤ 0.789 by linarith only [u.bp.1]) 2
  have m := mul_le_mul (show 0.203 ≤ 1-u.l by linarith only [nu.2,u.bh.1])
    (show 0.788 ≤ 1-u.p by linarith only [u.bp.2]) (by norm_num) (by linarith only [u.bl.2])
  have k := mul_le_mul (show 1-u.g ≤ 0.276 by linarith only [u.bg.1])
    (show 1+u.g-2*u.l ≤ 0.175 by linarith only [u.bg.2,u.bl.1])
    (by linarith only [u.bg.1,u.bl.2]) (by norm_num)
  linarith only [r,t,m,k]

theorem contact_iff (bal : u.balanced) (nu : u.Tight) {R S : ℝ} (h : |R|+|S| ≤ 1) :
    u.bill R S = 1 ↔ u.contacts R S := by
  obtain ⟨a,b,c⟩ := fold_diamond h
  rw [bill_fold,div_eq_iff u.posTarget.ne',one_mul,u.all_contacts bal nu a b c]
  rfl

theorem contact_distance (bal : u.balanced) (nu : u.Tight) (R S : ℝ) (h : |R|+|S| ≤ 1) :
    ∃ r s : ℝ, |r|+|s| ≤ 1 ∧ u.contacts r s ∧
      |r-R|+|s-S| ≤ 1000*(u.bill R S-1) := by
  obtain ⟨a,b,c⟩ := fold_diamond h
  have t : u.total (first R S) (last R S) = u.target*(u.bill R S) := by
    rw [u.bill_fold,mul_div_cancel₀ _ u.posTarget.ne']
  have k : 1 ≤ u.bill R S := by
    rw [u.bill_fold,le_div_iff₀ u.posTarget,one_mul]
    exact u.cover bal _ _ a b
  obtain ⟨x,z,l,g⟩ := u.close_to_contact bal nu _ _ (u.target*(u.bill R S-1)) a b c
    (by linarith only [t])
  obtain ⟨r,s,p,q,f⟩ := u.lift_contact R S x z l
  have bnd := mul_le_mul_of_nonneg_right (u.target_bound bal nu) (sub_nonneg.mpr k)
  exact ⟨r,s,p,q,by linarith only [g,f,bnd]⟩

end
end Board.Profile
