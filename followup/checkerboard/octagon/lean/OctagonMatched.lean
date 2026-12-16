import OctagonStability

/-! At the critical width we may take k=n after losing at most one column. -/
namespace CheckSquare
open Board Board.Grid Prellberg Prellberg.Conic
noncomputable section

variable {n m k : ℕ} {e : ℤ} {S : Finset Point}

theorem sharp_member {a : Point} (ha : a ∈ cells n e) (c : inside n m a)
    (d : a.1 ≠ (n:ℤ)-1) (b : n ≤ k) : shear n m a ∈ octagon m k := by
  simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at ha
  simp only [inside,abs_lt] at c
  simp only [octagon,square,shear,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,abs_le]
  omega

theorem sharp_rotated (h : S ⊆ cells n e) (a : noThree S) (b : n ≤ k) :
    (S.filter (inside n m)).card ≤ most (octagon m k)+2 := by
  let U := S.filter (inside n m)
  let P := fun p : Point => p.1 = (n:ℤ)-1
  let T := U.filter (fun t => ¬P t)
  have hU : U ⊆ S := Finset.filter_subset _ _
  have sm : U.card ≤ most (octagon m k)+2 := by
    have c : (U.filter P).card ≤ 2 := by
      apply le_trans (Finset.card_le_card (Finset.filter_subset_filter P hU))
      exact_mod_cast intercept a Prod.fst (by intro x y z s t; simp [Prellberg.Conic.det,←s,←t]) ((n:ℤ)-1)
    have d : (U.filter P).card+T.card=U.card := Finset.filter_card_add_filter_neg_card_eq_card P
    suffices T.card ≤ most (octagon m k) by omega
    have hT : T ⊆ U := Finset.filter_subset _ _
    have sub : T ⊆ S := hT.trans hU
    have par (p : Point) (hp : p ∈ T) : (p.1+p.2)%2=e :=
      (Finset.mem_filter.mp (h (sub hp))).2
    refine move (f:=shear n m) (fun q hq =>
      sharp_member (h (sub hq)) (Finset.mem_filter.mp (hT hq)).2
        (Finset.mem_filter.mp hq).2 b) ?_ ?_ ?_
    · intro p hp q hq eq
      obtain ⟨s,t⟩ := shear_eq (n:=n) (m:=m) (par p hp) (par q hq)
      rw [eq] at s t
      exact Prod.ext (by omega) (by omega)
    · intro p hp q hq r hr eq
      obtain ⟨s,t⟩ := shear_eq (n:=n) (m:=m) (par p hp) (par q hq)
      obtain ⟨u,v⟩ := shear_eq (n:=n) (m:=m) (par p hp) (par r hr)
      have det2 : 2*Prellberg.Conic.det (shear n m p) (shear n m q) (shear n m r) = -Prellberg.Conic.det p q r := by
        unfold Prellberg.Conic.det
        apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
        rw [show ∀ a b c d : ℤ, 2*(2*(a*b-c*d))=2*a*(2*b)-2*c*(2*d) by intros; ring,
          s,t,u,v]
        ring
      rw [eq] at det2
      omega
    · intro p hp q hq r hr
      exact a p (sub hp) q (sub hq) r (sub hr)
  exact sm

theorem matched (r : Root) (hn : 1 ≤ n) :
    let m := width (alpha r) n
    0.2375*(max 0 (2*(m:ℝ)-O (alpha r) m-8))^2 ≤
      n*((n:ℝ)*alpha r-D n) + 2.65 := by
  let m := width (alpha r) n
  let C := O (alpha r) m+2
  let b := (2*m-C-4)/4
  let s := 2*(m:ℝ)-C-6
  have h : Band r n m b := width_spec r hn C
  have hk : n ≤ ⌊(2*m:ℝ)/alpha r⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (alpha_pos r)]
    linarith only [h.hi]
  have a : (D n:ℝ) + intensity n b * (2*b*(s-2*b)) ≤ (n:ℝ)*alpha r + 17/(10*n) := by
    obtain ⟨e,he,S,sub,leg,c⟩ := maxColour n
    rw [← c]
    have p : ((S.filter (inside n m)).card:ℝ) ≤ C :=
      Nat.cast_le.mpr (sharp_rotated sub leg hk)
    refine le_trans ?_ (two_sides h he sub leg)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by unfold s; linarith only [p]) (by positivity)) h.nn)
  have v : 0 < (n:ℝ) := by positivity
  have q := mul_le_mul_of_nonneg_left a v.le
  have w : (n:ℝ)*intensity n b = steep ((b:ℝ)/n) := mul_div_cancel₀ _ v.ne'
  rw [mul_add,← mul_assoc,w,mul_add,
    show (n:ℝ)*(17/(10*n)) = 1.7 by field_simp;ring] at q
  have f : 0 ≤ 2*(b:ℝ)*(s-2*b) ∧ (max 0 s)^2/4-1 ≤ 2*(b:ℝ)*(s-2*b) :=
    rounding m C
  have l := mul_le_mul_of_nonneg_right (steep_range (by positivity) h.small).1 f.1
  have w : 2*(m:ℝ)-O (alpha r) m-8 = s := by unfold s C;push_cast;ring
  change 0.2375*(max 0 (2*(m:ℝ)-O (alpha r) m-8))^2 ≤ _
  rw [w]
  linarith only [q,l,f.2]

#print axioms CheckSquare.matched
end
end CheckSquare
