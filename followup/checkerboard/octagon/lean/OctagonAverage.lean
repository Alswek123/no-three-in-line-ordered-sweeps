import OctagonPairs

namespace CheckSquare
open Board Board.Grid Prellberg Prellberg.Conic
noncomputable section
variable {n m b k : ℕ} {e : ℤ} {u : Profile} {r : Root} {S : Finset Point}

theorem debit_sum (e : ℤ) {i : Fin 4} (hi : 2 ≤ i.val) (hm : m ≤ n) (b : ℕ) :
    (b:ℝ)*(2*m-b-3)/2 ≤ ∑ k ∈ levels n e i, debit m b (2*k+lineShift n e i) := by
  induction b with
  | zero => simp [debit]
  | succ b ih =>
    have z := (cut_count n (m-(b+1)) e hi).2 (by omega)
    have v : (m:ℝ)-(b+1) ≤ (↑(m-(b+1)):ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show m ≤ m-(b+1)+(b+1) by omega)
    have a : ∀ t : ℤ, debit m (b+1) t = debit m b t + cut (m-(b+1)) t :=
      fun t => Finset.sum_range_succ _ _
    simp only [a,Finset.sum_add_distrib]
    push_cast
    linarith only [z,ih,v]

theorem reduced_cost (u : Profile) (h : Band r n m b) (e : ℤ) :
    invoice n e (reduced u n e m b) ≤
      invoice n e (original u n e) - intensity n b * (2*b*(2*(m:ℝ)-b-3)) := by
  have hm : m ≤ n := by
    have hn := h.pos
    have a := mul_le_mul_of_nonneg_left (alpha_range r).2.le (Nat.cast_nonneg n)
    have g : (m:ℝ)-1 < n := by
      linarith only [h.lo,a,(show 0 < (n:ℝ) by positivity)]
    have w : (m:ℝ) < (n:ℝ)+1 := by linarith
    have : m < n+1 := by exact_mod_cast w
    omega
  have t : invoice n e (reduced u n e m b) =
      invoice n e (original u n e) - intensity n b * invoice n e (discount n e m b) := by
    simp only [invoice,reduced,Finset.sum_sub_distrib,←Finset.mul_sum]
    ring
  rw [t]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ h.nn) _
  rw [invoice,Fin.sum_univ_four]
  have c : ∀ i : Fin 4, 2 ≤ i.val →
      (b:ℝ)*(2*m-b-3)/2 ≤ ∑ k ∈ levels n e i, discount n e m b i k := by
    intro i hi
    simpa only [discount,if_neg (not_lt.mpr hi)] using debit_sum e hi hm b
  have l : ∀ i : Fin 4, i.val < 2 → ∑ k ∈ levels n e i, discount n e m b i k = 0 := by
    intro i hi
    simp [discount,hi]
  rw [l 0 (by decide),l 1 (by decide)]
  linarith only [c 2 (by decide),c 3 (by decide)]

def pairCount (m b : ℕ) (f : ℕ → ℕ) :=
  ∑ j ∈ Finset.range b, ((f (m+j+1):ℝ)+f (m-(j+1)))

theorem pair_sum (sub : S ⊆ cells n e) (leg : noThree S) (hk : n+1 ≤ k) (m b : ℕ)
    {f : ℕ → ℕ} (hf : ∀ a, most (octagon a k) ≤ f a) :
    ∑ a ∈ S, saving n m b a ≤ pairCount m b f := by
  have p : ∀ x, (∑ a ∈ S, if inside n x a then (1:ℝ) else 0) ≤ f x := by
    intro x
    rw [← Finset.sum_filter]
    simpa using (show ((S.filter (inside n x)).card:ℝ) ≤ f x from
      Nat.cast_le.mpr ((rotated sub leg hk).trans (hf x)))
  unfold saving pairCount
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (p _) (p _)

/-- Summing deficits over pairs of smaller and larger boards. -/
theorem across_scales (h : Band r n m b) (hk : n+1 ≤ k)
    {f : ℕ → ℕ} (hf : ∀ a, most (octagon a k) ≤ f a) :
    (D n:ℝ) + intensity n b * (2*b*(2*(m:ℝ)-b-3)-pairCount m b f) ≤
      (n:ℝ)*alpha r + 17/(10*n) := by
  obtain ⟨e,he,S,sub,leg,c⟩ := maxColour n
  obtain ⟨u,hu,hp⟩ := original_cost r h.pos e
  let w : Point → ℝ := fun a => if a ∈ S then 1 else 0
  let g : Point → ℝ := fun a => 1-intensity n b * saving n m b a
  have hw : Pack (n:=n) (e:=e) (fun q => w q.val) :=
    (unscaled he w _ (fun _ => rfl)).mp (indicator_feasible sub leg).1
  have z := pay_bound (reduced_nn hu h e) hw (f:=fun q => g q.val)
    (fun q => reduced_site hu h q)
  have sm : ∑ q : Site n e, g q.val*w q.val =
      (S.card:ℝ) - intensity n b*(∑ a ∈ S, saving n m b a) := by
    rw [Finset.sum_coe_sort (sites n e) (fun a => g a*w a),← cells_eq _ he]
    have d := Finset.sum_subset (f:=fun a => g a*w a) sub (by intro a _ h; simp [w,h])
    rw [← d]
    calc
      _ = ∑ a ∈ S, g a := Finset.sum_congr rfl (fun a ha => by simp [w,ha])
      _ = _ := by simp [g,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [sm,c] at z
  have v := mul_le_mul_of_nonneg_left (pair_sum sub leg hk m b hf) h.nn
  linarith only [z,hp,reduced_cost u h e,v]

end
end CheckSquare
