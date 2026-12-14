import DerivativeBill
import Denominator

/-! A uniform periodic correction for weights that are multiples of 1/d.
No rounding of real parameters occurs in this result. -/
namespace Board.Grid
noncomputable section

variable {n d : ℕ} {e : ℤ} {u : Profile} {r : Root}

theorem moved_invoice (e : ℤ) (s : ℝ) :
    invoice n e (gridPrices n e (expandFee (u.moveP s)) (expandFee (u.moveQ s))) =
      invoice n e (posted n e u)+s*invoice n e (derivatives n e u) := by
  have v (i : Fin 4) (k : ℤ) :
      gridPrices n e (expandFee (u.moveP s)) (expandFee (u.moveQ s)) i k =
      posted n e u i k+s*derivatives n e u i k := by
    unfold posted derivatives gridPrices
    split <;> rfl
  unfold invoice
  simp_rw [v,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem moved_estimate (a : u.Exact r) (hn : 1 ≤ n) (e : ℤ) {s : ℝ}
    (hs : -u.back ≤ s) (he : s ≤ u.j) :
    invoice n e (posted n e u)+s*invoice n e (derivatives n e u) ≤
      n*(alpha r*u.target + s*(alpha r*u.slope-u.sep*u.gamma))+4/(3*n) := by
  have p : MidBound (expandFee (u.moveP s)) 1 := by
    intro x y
    simpa only [mul_one] using u.moveP_mid hs he x y
  have q : MidBound (expandFee (u.moveQ s)) 0 := by
    intro x y
    simpa only [mul_zero,zero_mul,add_zero] using u.moveQ_mid hs x y
  have h := rate_cost hn e
    (expand_valid (u.contMoveP s) fun t ht => u.moveP_pos hs ht.2)
    (expand_valid (u.contMoveQ s) fun t _ => u.moveQ_pos hs t) zero_le_one p q
  rw [expand_cost (u.contMoveP s),expand_cost (u.contMoveQ s),moved_invoice] at h
  rw [← u.moved_cost a]
  exact h.trans (le_of_eq (by ring))

theorem combined (a : u.Exact r) {m K B R N : ℝ} (hm : 0 ≤ m)
    (h : m*(u.target*K)+u.phi (m*(u.slope*K-R)) ≤ m*B)
    (b : ∀ s : ℝ, -u.back ≤ s → s ≤ u.j →
      B+s*R ≤ N*(alpha r*u.target+s*(alpha r*u.slope-u.sep*u.gamma))+4/(3*N)) :
    let D := N*alpha r-K
    u.phi (m*(N*u.sep*u.gamma-u.slope*D)) ≤ m*(u.target*D+4/(3*N)) := by
  let x := R-N*(alpha r*u.slope-u.sep*u.gamma)
  have q : -u.back ≤ u.j := by linarith [u.pj,u.back_pos]
  have v : ∃ s, -u.back ≤ s ∧ s ≤ u.j ∧ u.phi (m*x) ≤ s*(m*x) := by
    rcases le_total 0 (m*x) with k|k
    · exact ⟨u.j,q,le_rfl,u.right_slope k⟩
    exact ⟨-u.back,le_rfl,q,u.left_slope a.bal k⟩
  obtain ⟨s,l,r₁,w⟩ := v
  have z := u.subadd_phi a (m*(u.slope*K-R)) (m*x)
  dsimp only
  rw [show m*(N*u.sep*u.gamma-u.slope*(N*alpha r-K)) =
    m*(u.slope*K-R)+m*x by unfold x; ring]
  unfold x at z w ⊢
  linarith only [z,w,h,mul_le_mul_of_nonneg_left (b s l r₁) hm]

end
end Board.Grid

namespace Prellberg
open Board Board.Grid
noncomputable section
variable {n d : ℕ} {e : ℤ} {u : Profile} {r : Root} {w : ℤ × ℤ → ℝ}

theorem periodic_estimate (a : u.Exact r) (hn : 1 ≤ n) (he : e=0 ∨ e=1)
    (hw : feasible n e w) (hm : multiples n e d w) :
    let D := n*alpha r-(∑ p ∈ cells n e, w p)
    u.phi (d*(n*u.sep*u.gamma-u.slope*D)) ≤ d*(u.target*D+4/(3*n)) := by
  let v := fun p : Site n e => w p.val
  have hv := (unscaled he w v fun _ => rfl).mp hw
  have eq : (∑ p ∈ cells n e, w p) = (∑ p, v p) := by
    rw [cells_eq n he,← Finset.sum_coe_sort]
  have h (q : Site n e) : ∃ m : ℕ, (m:ℝ)=d*v q :=
    hm q.val (by rw [cells_eq _ he]; exact q.property)
  rw [eq]
  exact combined a (Nat.cast_nonneg _) (phase_cut a hn hv h)
    (fun _ lo hi => moved_estimate a hn e lo hi)

/-- The unscaled correction is uniform in the choice of colour. -/
theorem periodic_cut :
    ∃ (r : Root) (u : Profile), u.Exact r ∧ middleRoot (alpha r) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ e : ℤ, (e=0 ∨ e=1) →
      ∀ d : ℕ, 1 ≤ d → ∀ w, feasible n e w → multiples n e d w →
        let D := n*alpha r-(∑ p ∈ cells n e, w p)
        u.phi (d*(n*u.sep*u.gamma-u.slope*D)) ≤ d*(u.target*D+4/(3*n)) := by
  obtain ⟨r⟩ := rootExists
  obtain ⟨u,a⟩ := profileExists r
  exact ⟨r,u,a,root_order r,fun _ hn _ he _ _ _ hw hm => periodic_estimate a hn he hw hm⟩

#print axioms Prellberg.periodic_cut
end
end Prellberg
