import RankLift

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! A finite time telescope for the count estimate. We can charge
a potential at the old curve, then the actual change of the curve with
the new time fixed. This avoids interchanging two varying ranks. -/

theorem slope_step {x W V E R H D : ℝ}
    (hr : x ≤ R - (V-W) + H) (hd : R ≤ V-D+E) :
    x ≤ W-D+(E+H) := by
  linarith only [hr,hd]

theorem flow {m : ℕ} (U R H E V W : ℕ → ℝ)
    (time : ∀ j, j < m → U j ≤ R j - (V j-W j) + H j)
    (loss : ∀ j, j < m → R j ≤ V j-W (j+1)+E j) :
    ∑ j ∈ range m, U j ≤ W 0 - W m + ∑ j ∈ range m, (E j+H j) := by
  have h : (∑ j ∈ range m, U j) ≤
      ∑ j ∈ range m, (W j-W (j+1)+(E j+H j)) :=
    sum_le_sum fun i hi =>
      slope_step (time i (mem_range.mp hi)) (loss i (mem_range.mp hi))
  have t := sum_range_sub (fun i => -W i) m
  simp only [sub_neg_eq_add,neg_add_eq_sub] at t
  simpa only [sum_add_distrib, t] using h

theorem count {m : ℕ} (U R H E V W : ℕ → ℝ)
    (time : ∀ j, j < m → U j ≤ R j - (V j-W j) + H j)
    (loss : ∀ j, j < m → R j ≤ V j-W (j+1)+E j)
    {C b L n f e : ℝ} (hl : 0 ≤ L)
    (h0 : W 0 ≤ b) (hend : 0 ≤ W m)
    (err : ∑ j ∈ range m, (E j+H j) ≤ e)
    (bill : C ≤ L*(∑ j ∈ range m, U j)+f)
    (size : L*(b+e)+f ≤ n) :
    C ≤ n := by
  have h := flow U R H E V W time loss
  have w : (∑ j ∈ range m, U j) ≤ b+e := by
    linarith only [h,h0,hend,err]
  linarith only [bill,mul_le_mul_of_nonneg_left w hl,size]

/-- A capacity-curve evaluation supported on a finite quadrature.
Each time step can use any index set of nonnegative node weights. -/
theorem integrate {ι : Type} (s : Finset ι) (p B W V A H : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (test : ∀ i ∈ s, B i + (V i-W i) ≤ A i + H i) :
    (∑ i ∈ s, p i*B i) ≤ (∑ i ∈ s, p i*A i) -
      ((∑ i ∈ s, p i*V i)-(∑ i ∈ s, p i*W i)) +
      ∑ i ∈ s, p i*H i := by
  simp only [← sum_sub_distrib,← sum_add_distrib]
  exact sum_le_sum fun i hi => by
    linarith only [mul_le_mul_of_nonneg_left (test i hi) (hp i hi)]

end Ranked
end Reveal
