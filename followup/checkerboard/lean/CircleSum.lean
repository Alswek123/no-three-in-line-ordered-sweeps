import CircleCost

/-! Subadditivity, with both sides of the seam checked. -/
namespace Board.Profile
noncomputable section

variable (u : Profile) {r : Root}

theorem no_wrap {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) :
    u.fee (x+y) ≤ u.fee x + u.fee y := by
  have hy := hx.trans xy
  rcases le_total y u.notch with b|b
  · rw [u.early hx (xy.trans b),u.early hy b]
    apply max_le <;> simp only [shortFee,longFee]
    · linarith only [mul_nonneg hx hy]
    have z : y-x ≤ u.notch := by linarith
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr xy) z 2]
  rw [u.late b, u.late (show u.notch ≤ x+y by linarith)]
  rcases le_total x u.notch with h|h
  · rw [u.early hx h]
    unfold longFee shortFee
    linarith only [mul_le_mul_of_nonneg_left xy hx,sq_nonneg x]
  rw [u.late h]
  unfold longFee
  linarith only [mul_le_mul h b u.notch_pos.le hx,sq_nonneg u.notch]

theorem wrap (a : u.Exact r) {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y)
    (hy : y ≤ u.sep) (h : u.sep ≤ x+y) :
    u.fee (x+y-u.sep) ≤ u.fee x + u.fee y := by
  have z := sub_nonneg.mpr h
  rcases le_total x u.notch with t|t
  · rw [u.early hx t,u.early z (by linarith only [hy,t])]
    unfold shortFee
    linarith only [u.positive_fee a.bal (hx.trans xy) hy,
      mul_nonneg (sub_nonneg.mpr hy)
        (show 0 ≤ u.j-x-(x+y-u.sep) by linarith [u.j_min a])]
  have y0 := t.trans xy
  have e := u.end_value a.bal
  rw [u.late t,u.late y0]
  have k := mul_nonneg (sub_nonneg.mpr (xy.trans hy)) (sub_nonneg.mpr hy)
  rcases le_total u.notch (x+y-u.sep) with f|f
  · rw [u.late f]
    unfold longFee
    linarith only [k,e]
  rw [u.early z f]
  unfold longFee shortFee
  have b : 0 ≤ 2*u.sep-3*u.notch-(x+y-u.sep) := by linarith only [f,u.notch_small]
  linarith only [e,mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr y0),
    mul_nonneg (sub_nonneg.mpr f) b]

theorem subadd_ordered (a : u.Exact r) {x y : ℝ} (h : u.phase x ≤ u.phase y) :
    u.phi (x+y) ≤ u.phi x + u.phi y := by
  obtain ⟨k,t⟩ := u.repr x
  obtain ⟨l,s⟩ := u.repr y
  obtain ⟨p,q⟩ := u.phase_mem x
  obtain ⟨v,w⟩ := u.phase_mem y
  rcases le_total (u.phase x+u.phase y) u.sep with b|b
  · rw [u.representative a.bal (k+l)
        (show x+y = (u.phase x+u.phase y)+((k+l:ℤ):ℝ)*u.sep by
            push_cast; linarith only [t,s]) (add_nonneg p v) b]
    exact u.no_wrap p h
  rw [u.representative a.bal (k+l+1)
        (show x+y = (u.phase x+u.phase y-u.sep)+((k+l+1:ℤ):ℝ)*u.sep by
            push_cast; linarith only [t,s]) (sub_nonneg.mpr b) (by linarith)]
  exact u.wrap a p h w.le b

theorem subadd_phi (a : u.Exact r) (x y : ℝ) : u.phi (x+y) ≤ u.phi x + u.phi y := by
  rcases le_total (u.phase x) (u.phase y) with h|h
  · exact u.subadd_ordered a h
  rw [add_comm,add_comm (u.phi x)]
  exact u.subadd_ordered a h

theorem sum_phi (a : u.Exact r) {α : Type} (S : Finset α) (f : α → ℝ) :
    u.phi (∑ t ∈ S, f t) ≤ ∑ t ∈ S, u.phi (f t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [u.phi_zero a.bal]
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (u.subadd_phi a _ _).trans (add_le_add le_rfl ih)

theorem times_phi (a : u.Exact r) (k : ℕ) (x : ℝ) :
    u.phi (k*x) ≤ k*u.phi x := by
  induction k with
  | zero => simp [u.phi_zero a.bal]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul,add_mul,one_mul,one_mul]
    exact (u.subadd_phi a _ _).trans (add_le_add ih le_rfl)

theorem max_fee (a : u.Exact r) (x : ℝ) : u.phi x ≤ u.back^2/2 := by
  have b := a.bal
  unfold balanced at b
  have h : u.j^2-u.back^2 = u.notch^2 := by
    unfold j back notch
    linear_combination b
  apply max_le
  · unfold shortFee
    linarith only [h,sq_nonneg (u.phase x-u.j/2),
      pow_le_pow_left₀ (by linarith [u.notch_pos] : 0 ≤ 2*u.notch) (u.j_min a) 2,
      sq_nonneg u.notch]
  unfold longFee
  linarith only [h,sq_nonneg (u.phase x-u.j)]

end
end Board.Profile
