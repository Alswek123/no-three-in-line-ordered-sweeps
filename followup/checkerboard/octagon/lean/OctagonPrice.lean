import OctagonBoard

/-! Outside the central square the diagonal price has been clipped to zero.
    Its negative continuation measures an extra cost at each selected point. -/
namespace CheckSquare
open Board Board.Grid Board.Profile
noncomputable section

variable {u : Profile} {r : Root} {n : ℕ} {e : ℤ}

theorem smallTarget (hu : u.Exact r) : u.target ≤ 0.79643 := by
  have ht : u.target = -1369*r.t^2/27669-3052*r.t/9223+9255/9223 := by
    unfold Profile.target Profile.lineQ Profile.rawQ Profile.base Profile.c
    rw [hu.hp,hu.hh,hu.hg,hu.hl]
    have h := r.eq
    unfold Board.poly at h
    linear_combination (658*r.t/83007+453/9223)*h
  have lo := r.lo
  norm_num [Board.B,Board.L] at lo
  have l : 0.57609 ≤ r.t := by linarith
  linarith only [ht,l,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.57609) l 2]

theorem pointCost (hu : u.Exact r) {x z : ℝ} (hxz : x ≤ z) (hz : z ≤ 1)
    (hs : 1 ≤ x+z) :
    1+1.46*max 0 (u.p-x) ≤ u.priceP x/u.target+u.priceP z/u.target+
      u.priceQ (x+z-1)/u.target+u.priceQ (1+x-z)/u.target := by
  rw [← add_div, ← add_div, ← add_div,le_div_iff₀ u.posTarget]
  rcases le_total u.p x with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    simpa using u.cover hu.bal x z hxz hz
  rw [max_eq_right (sub_nonneg.mpr h)]
  have bal := hu.bal
  unfold balanced at bal
  have hit := u.contact x z
  unfold targetQ at hit
  rw [bal,u.lp] at hit
  have l : 1.46*u.target ≤ 2*u.l-x-u.p := by
    linarith [smallTarget hu,hu.narrow.1,u.bp.2]
  have a : x+z-1 ≤ 2*u.l-u.g := by linarith [hu.narrow.1,u.bp.2,u.bg.2]
  have b : 1+x-z ≤ 2*u.l-u.g := by linarith [hu.narrow.1,u.bp.2,u.bg.2]
  linarith only [hit, mul_le_mul_of_nonneg_right l (sub_nonneg.mpr h),
    u.raw_le _ a,u.raw_le _ b,(u.push x z).2,u.gain_ge (u.d-z),u.posP x]

def excess (z t : ℝ) : ℝ := max 0 (|t|-z/2)

def overhang (r : Root) {n : ℕ} {e : ℤ} (q : Site n e) :=
  cost4 (gridPrices n e (excess (alpha r)) (fun _ => 0)) e q.val.1 q.val.2

theorem siteCost (hu : u.Exact r) (hn : 1 ≤ n) (q : Site n e) :
    1+1.46*overhang r q ≤ cost4 (gridPrices n e
      (expandFee fun t => u.priceP t/u.target)
      (expandFee fun t => u.priceQ t/u.target)) e q.val.1 q.val.2 := by
  obtain ⟨a,b,ha,hb,w⟩ := site_fees hn q
  obtain ⟨x,z,hxz,hz,hs,H⟩ := sort_fees a b ha hb
  have t : excess (alpha r) = expandFee (fun s => max 0 (u.p-s)) := by
    funext s
    unfold excess expandFee alpha
    rw [hu.parameter]
    congr 1
    ring
  have e0 : (fun _ : ℝ => (0:ℝ)) = expandFee (fun _ => 0) := rfl
  have eq : overhang r q = max 0 (u.p-x) := by
    unfold overhang
    rw [t,e0,w,H]
    have b0 : u.p-z ≤ 0 := by linarith [u.bp.2]
    simp [max_eq_left b0]
  rw [eq,w,H]
  exact pointCost hu hxz hz hs

end
end CheckSquare
