import OctagonPrice

namespace CheckSquare
open Board Board.Grid Board.Profile Prellberg Prellberg.Conic
noncomputable section

variable {n : ℕ} {e : ℤ} {S : Finset Point}

def tail (z : ℝ) (n : ℕ) (a : Point) : ℝ :=
  max 0 (|(a.1:ℝ)+a.2+1-n|/n-z/2)+max 0 (|(a.1:ℝ)-a.2|/n-z/2)

lemma tail_nonneg (z : ℝ) (n : ℕ) (a : Point) : 0 ≤ tail z n a :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem tail_eq (r : Root) (q : Site n e) :
    overhang r q = tail (alpha r) n q.val := by
  obtain ⟨_,_,i,j⟩ := board_info q
  change 0+0+excess (alpha r) (((level e 2 q.val:ℝ)+shift n e 2)/radius n)+
    excess (alpha r) (((level e 3 q.val:ℝ)+shift n e 3)/radius n) = _
  rw [i,j]
  unfold tail radius center excess
  rw [zero_add,zero_add,show ((q.val.1:ℝ)-((n:ℝ)-1)/2+
      ((q.val.2:ℝ)-((n:ℝ)-1)/2))/2/((n:ℝ)/2) =
        ((q.val.1:ℝ)+q.val.2+1-n)/n by ring,
      show ((q.val.1:ℝ)-((n:ℝ)-1)/2-
      ((q.val.2:ℝ)-((n:ℝ)-1)/2))/2/((n:ℝ)/2) =
        ((q.val.1:ℝ)-q.val.2)/n by ring,
      abs_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- A first-moment bound on both signed diagonal projections outside the cut. -/
theorem concentration (r : Root) (hn : 1 ≤ n) (he : e=0 ∨ e=1)
    (sub : S ⊆ cells n e) (legal : noThree S) :
    (S.card:ℝ) + 1.46*(∑ a ∈ S, tail (alpha r) n a) ≤
      (n:ℝ)*alpha r + 17/(10*n) := by
  obtain ⟨u,hExact,⟨hp,hq,pp,pq,h⟩,mass⟩ := profile_attain r
  have v := grid_valid hn e (P:=expandFee fun t => u.priceP t/u.target)
    (Q:=expandFee fun t => u.priceQ t/u.target)
    (fun _ => div_nonneg (u.posP _) u.posTarget.le)
    (fun _ => div_nonneg (u.posQ _) u.posTarget.le)
    (expand_cover h)
  have t := rate_cost hn e (expand_valid hp pp) (expand_valid hq pq)
    (div_nonneg zero_le_one u.posTarget.le) (p_bound u) (q_bound u)
  let w : Point → ℝ := fun a => if a ∈ S then 1 else 0
  have hw : Pack (n:=n) (e:=e) (fun q => w q.val) :=
    (unscaled he w _ (fun _ => rfl)).mp (indicator_feasible sub legal).1
  have b := pay_bound v.1 hw (f:=fun q => 1+1.46*tail (alpha r) n q.val)
    (fun q => by simpa only [tail_eq] using siteCost hExact hn q)
  have sm : ∑ q : Site n e, (1+1.46*tail (alpha r) n q.val)*w q.val =
      (S.card:ℝ) + 1.46*(∑ a ∈ S, tail (alpha r) n a) := by
    rw [Finset.sum_coe_sort (sites n e) (fun a => (1+1.46*tail (alpha r) n a)*w a),
      ← cells_eq _ he]
    have z := Finset.sum_subset (f:=fun a => (1+1.46*tail (alpha r) n a)*w a) sub
      (by intro a _ h; simp [w,h])
    rw [← z]
    calc
      _ = ∑ a ∈ S, (1+1.46*tail (alpha r) n a) :=
        Finset.sum_congr rfl (fun a ha => by simp [w,ha])
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]
  rw [sm] at b
  refine b.trans (t.trans ?_)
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

end
end CheckSquare
