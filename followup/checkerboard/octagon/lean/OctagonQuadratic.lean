import OctagonAdjusted
import OctagonMap

namespace CheckSquare
open Board Board.Grid Prellberg Prellberg.Conic
noncomputable section
variable {n m b k : ℕ} {e : ℤ} {u : Profile} {r : Root} {S : Finset Point}

theorem adjusted_cost (u : Profile) (h : Band r n m b) (e : ℤ) :
    invoice n e (adjusted u n e m b) ≤
      invoice n e (original u n e) + intensity n b * (4*b*(-(m:ℝ)+b+3)) := by
  have hm : m ≤ n := by
    have hn := h.pos
    have a := mul_le_mul_of_nonneg_left (alpha_range r).2.le (Nat.cast_nonneg n)
    have g : (m:ℝ)-1 < n := by
      linarith only [h.lo,a,(show 0 < (n:ℝ) by positivity)]
    have w : (m:ℝ) < (n:ℝ)+1 := by linarith
    have : m < n+1 := by exact_mod_cast w
    omega
  have t : invoice n e (adjusted u n e m b) =
      invoice n e (original u n e) + intensity n b * invoice n e (bill n e m b) := by
    simp only [invoice,adjusted,Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  rw [t]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bill_cost e hm b) h.nn)

theorem original_cost (r : Root) (hn : 1 ≤ n) (e : ℤ) :
    ∃ u : Profile, u.Exact r ∧ invoice n e (original u n e) ≤
      (n:ℝ)*alpha r + 17/(10*n) := by
  obtain ⟨u,hExact,⟨hp,hq,pp,pq,_⟩,mass⟩ := profile_attain r
  have t := rate_cost hn e (expand_valid hp pp) (expand_valid hq pq)
    (div_nonneg zero_le_one u.posTarget.le) (p_bound u) (q_bound u)
  refine ⟨u,hExact,t.trans ?_⟩
  rw [expand_cost hp,expand_cost hq]
  unfold expense at mass
  rw [← mass]
  apply add_le_add
  · exact le_of_eq (by ring)
  · have hn' : 0 < (n:ℝ) := by positivity
    have ht := u.posTarget
    have a := u.target_lower hExact.narrow
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right a hn'.le,hn']

/-- Charge the vacant inner levels and the occupied outer levels together. -/
theorem two_sides (h : Band r n m b) (he : e=0 ∨ e=1)
    (sub : S ⊆ cells n e) (legal : noThree S) :
    (S.card:ℝ) + intensity n b * (2*b*(2*m-((S.filter (inside n m)).card:ℝ)-6-2*b)) ≤
      (n:ℝ)*alpha r + 17/(10*n) := by
  obtain ⟨u,hu,hp⟩ := original_cost r h.pos e
  let w : Point → ℝ := fun a => if a ∈ S then 1 else 0
  let f : Point → ℝ := fun a => 1-(if inside n m a then 2*intensity n b*b else 0)
  have hw : Pack (n:=n) (e:=e) (fun q => w q.val) :=
    (unscaled he w _ (fun _ => rfl)).mp (indicator_feasible sub legal).1
  have c := pay_bound (adjusted_nn hu h e) hw (f:=fun q => f q.val)
    (fun q => new_cost hu h q)
  have sm : ∑ q : Site n e, f q.val*w q.val =
      (S.card:ℝ) - ((S.filter (inside n m)).card:ℝ)*(2*intensity n b*b) := by
    rw [Finset.sum_coe_sort (sites n e) (fun a => f a*w a),← cells_eq _ he]
    have z := Finset.sum_subset (f:=fun a => f a*w a) sub (by intro a _ h; simp [w,h])
    rw [← z]
    calc
      _ = ∑ a ∈ S, f a := Finset.sum_congr rfl (fun a ha => by simp [w,ha])
      _ = _ := by simp [f,Finset.sum_sub_distrib,←Finset.sum_filter]
  rw [sm] at c
  linarith only [c,hp,adjusted_cost u h e]

/-- Pointwise finite inequality on the critical scale. -/
theorem critical (h : Band r n m b) (hk : n+1 ≤ k) :
    (D n:ℝ) + intensity n b * (2*b*(2*m-(most (octagon m k):ℝ)-6-2*b)) ≤
      (n:ℝ)*alpha r + 17/(10*n) := by
  obtain ⟨e,he,S,sub,leg,c⟩ := maxColour n
  rw [← c]
  have p : ((S.filter (inside n m)).card:ℝ) ≤ most (octagon m k) :=
    Nat.cast_le.mpr (rotated sub leg hk)
  refine le_trans ?_ (two_sides h he sub leg)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith only [p]) (by positivity)) h.nn)

end
end CheckSquare
