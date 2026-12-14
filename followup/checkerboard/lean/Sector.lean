import Bias
import FiniteRate

/-! Applying the two price lists to the same finite packing. -/
namespace Board.Grid
noncomputable section

variable {n : ℕ} {e : ℤ} {u : Profile} {r : Root}

def posted (n : ℕ) (e : ℤ) (u : Profile) :=
  gridPrices n e (expandFee u.priceP) (expandFee u.priceQ)

theorem site_label (a : u.Exact r) (hn : 1 ≤ n) (q : Site n e) :
    ∃ i : ℕ, ∀ (s : ℝ) (hs : |s| ≤ 1/50),
      u.target+s*u.slope-s*u.sep*i ≤
      cost4 (posted n e (a.tilt s hs)) e q.val.1 q.val.2 := by
  obtain ⟨x,y,hx,hy,h⟩ := site_fees hn q
  obtain ⟨v,z,hv,hz,_,t⟩ := sort_fees _ _ hx hy
  refine ⟨u.label v z,fun s hs => ?_⟩
  rw [posted,h,t]
  exact a.both s hs v z hv hz

theorem posted_cost (v : Profile) (hn : 1 ≤ n) (e : ℤ) :
    invoice n e (posted n e v) ≤ n * (4*(prim v.priceP 1 + prim v.priceQ 1))+4/(3*n) := by
  have p : MidBound (expandFee v.priceP) 1 := by
    intro x y
    simpa only [mul_one] using v.p_mid x y
  have q : MidBound (expandFee v.priceQ) 0 := by
    intro x y
    simpa only [mul_zero,zero_mul,add_zero] using v.q_mid x y
  have h := rate_cost hn e (expand_valid v.contP fun t _ => v.posP t)
    (expand_valid v.contQ fun t _ => v.posQ t) zero_le_one p q
  rw [expand_cost v.contP,expand_cost v.contQ] at h
  refine h.trans (le_of_eq ?_)
  ring

theorem support (a : u.Exact r) (hn : 1 ≤ n) {w : Site n e → ℝ} (hw : Pack w) :
    ∃ label : Site n e → ℕ, ∀ s : ℝ, |s| ≤ 1/50 →
    -s*u.sep*((∑ q, (label q:ℝ)*w q)-n*u.gamma) ≤
      (u.target+s*u.slope)*(n*alpha r-(∑ q, w q))+4/(3*n) := by
  choose label hl using (site_label a hn (e:=e))
  refine ⟨label,fun s hs => ?_⟩
  let v := a.tilt s hs
  have h : ∀ r k, 0 ≤ posted n e v r k :=
    grid_pos (P:=expandFee v.priceP) (Q:=expandFee v.priceQ)
      (fun _ => v.posP _) (fun _ => v.posQ _)
  have b := (pay_bound h hw (f:=fun q => u.target+s*u.slope-s*u.sep*label q)
    (fun q => hl q s hs)).trans (posted_cost v hn e)
  dsimp only [v] at b
  rw [a.bill] at b
  simp_rw [sub_mul, mul_assoc (s*u.sep),Finset.sum_sub_distrib,← Finset.mul_sum] at b
  linarith only [b]

private theorem error_estimate (a : u.Exact r) (D E d : ℝ) (hd : 0 ≤ d)
    (h : ∀ s : ℝ, |s| ≤ 1/50 →
      -s*u.sep*E ≤ (u.target+s*u.slope)*D+4/3*d) :
    -1.7*d ≤ D ∧ |D| ≤ 6*(D+2*d) ∧ |E| ≤ 300*(D+2*d) := by
  have lo := u.target_lower a.narrow
  have hi := a.target_upper
  obtain ⟨sep,_,sl,sh,_⟩ := u.constants
  have dl : -1.7*d ≤ D := by
    by_contra! b
    have neg : D ≤ 0 := by linarith
    linarith only [h 0 (by norm_num),hd,b,mul_le_mul_of_nonpos_right lo neg]
  have er (s X : ℝ) (hs : |s| ≤ 1/50) (eq : -s*E=X/50) : X ≤ 300*(D+2*d) := by
    by_cases hx : X ≤ 0
    · linarith
    have val := h s hs
    rw [show -s*u.sep*E=u.sep*(X/50) by rw [← eq]; ring] at val
    have l := mul_le_mul_of_nonneg_right sep (show 0 ≤ X/50 by linarith)
    obtain ⟨hl,hh⟩ := abs_le.mp hs
    have low : 0.75 ≤ u.target+s*u.slope := by
      linarith only [lo,sh,mul_le_mul_of_nonneg_right hl sl]
    have high : u.target+s*u.slope ≤ 0.85 := by
      linarith only [hi,sh,mul_le_mul_of_nonneg_right hh sl]
    rcases le_total 0 D with p|p
    · linarith only [mul_le_mul_of_nonneg_right high p,p,hd,l,val]
    · linarith only [mul_le_mul_of_nonpos_right low p,dl,hd,l,val]
  refine ⟨dl,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨?_,er (-1/50) E (by apply abs_le.mpr; norm_num) (by ring)⟩⟩
  linarith only [er (1/50) (-E) (by apply abs_le.mpr; norm_num) (by ring)]

theorem stability (a : u.Exact r) (hn : 1 ≤ n) {w : Site n e → ℝ} (hw : Pack w) :
    ∃ label : Site n e → ℕ,
    let D := n*alpha r-(∑ q, w q)
    let U := D+2*(1/(n:ℝ))
    (-1.7)*(1/(n:ℝ)) ≤ D ∧ |D| ≤ 6*U ∧
    |(∑ q, (label q:ℝ)*w q)-n*u.gamma| ≤ 300*U := by
  obtain ⟨label,hl⟩ := support a hn hw
  refine ⟨label,error_estimate a _ _ _ (by positivity) ?_⟩
  intro s hs
  rw [show (4:ℝ)/3*(1/n)=4/(3*n) by ring]
  exact hl s hs

end
end Board.Grid
