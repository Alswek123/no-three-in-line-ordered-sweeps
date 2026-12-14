import Transition
import Sector

/-! Add local circle inequalities for all sites and all spare capacity.
Multiplying by the denominator before summing also handles rational weights. -/
namespace Board.Grid
noncomputable section
variable {n d : ℕ} {e : ℤ} {u : Profile} {r : Root} {w : Site n e → ℝ}

def derivatives (n : ℕ) (e : ℤ) (u : Profile) :=
  gridPrices n e (expandFee u.starP) (expandFee u.starQ)

theorem spare (a : u.Exact r) (i : Fin 4) (k : ℤ) :
    u.phi (-derivatives n e u i k) ≤ posted n e u i k := by
  unfold derivatives posted gridPrices
  split
  · exact u.holeQ a _
  exact u.holeP a (sub_le_self 1 (abs_nonneg _))

theorem site_residue (a : u.Exact r) (hn : 1 ≤ n) (q : Site n e) :
    u.phi (u.slope-cost4 (derivatives n e u) e q.val.1 q.val.2) ≤
      cost4 (posted n e u) e q.val.1 q.val.2-u.target := by
  obtain ⟨x,y,hx,hy,h⟩ := site_fees hn q
  obtain ⟨v,z,hv,hz,p,t⟩ := sort_fees _ _ hx hy
  rw [posted,derivatives,h,h,t,t]
  exact u.site_phi a hv hz p

def feeSum (p : Loads) (w : Site n e → ℝ) :=
  ∑ q, cost4 p e q.val.1 q.val.2*w q

theorem not_collected (p : Loads) (w : Site n e → ℝ) :
    invoice n e p-feeSum p w =
    ∑ i, ∑ k ∈ levels n e i, p i k*(2-load w i k) := by
  have t : feeSum p w = ∑ i, ∑ k ∈ levels n e i, p i k*load w i k := by
    unfold feeSum
    simp_rw [← cost_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => pay_line p w i
  rw [t,invoice,mul_comm]
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]

theorem integer_holes (hw : Pack w) (h : ∀ q, ∃ m : ℕ, (m:ℝ) = d*w q)
    (i : Fin 4) (k : ℤ) :
    ∃ j : ℕ, (j:ℝ) = d*(2-load w i k) := by
  choose m hm using h
  let s := ∑ q : Site n e, if level e i q = k then m q else 0
  have eq : (s:ℝ) = d*load w i k := by
    unfold s load
    rw [Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    split <;> simp [hm]
  have p : (s:ℝ) ≤ d*2 := by
    rw [eq]
    exact mul_le_mul_of_nonneg_left (hw.2 i k) (by positivity)
  have k₁ : s ≤ d*2 := by exact_mod_cast p
  refine ⟨d*2-s,?_⟩
  rw [Nat.cast_sub k₁,Nat.cast_mul,eq,Nat.cast_ofNat,mul_sub]

theorem vacancies (a : u.Exact r) (hw : Pack w)
    (h : ∀ q, ∃ m : ℕ, (m:ℝ) = d*w q) :
    u.phi (-(d*(invoice n e (derivatives n e u)-feeSum (derivatives n e u) w))) ≤
      d*(invoice n e (posted n e u)-feeSum (posted n e u) w) := by
  rw [not_collected,not_collected]
  simp_rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply le_trans (u.sum_phi a _ _)
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (u.sum_phi a _ _)
  apply Finset.sum_le_sum
  intro k _
  obtain ⟨j,hj⟩ := integer_holes hw h i k
  have t := (u.times_phi a j (-derivatives n e u i k)).trans
    (mul_le_mul_of_nonneg_left (spare a i k) (Nat.cast_nonneg j))
  rw [hj] at t
  convert t using 1 <;> ring_nf

theorem places (a : u.Exact r) (hn : 1 ≤ n)
    (h : ∀ q, ∃ m : ℕ, (m:ℝ) = d*w q) :
    u.phi (d*(u.slope*(∑ q, w q)-feeSum (derivatives n e u) w)) ≤
      d*(feeSum (posted n e u) w-u.target*(∑ q, w q)) := by
  unfold feeSum
  simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply le_trans (u.sum_phi a _ _)
  apply Finset.sum_le_sum
  intro q _
  obtain ⟨j,hj⟩ := h q
  have t := (u.times_phi a j _).trans
    (mul_le_mul_of_nonneg_left (site_residue a hn q) (Nat.cast_nonneg j))
  rw [hj] at t
  convert t using 1 <;> ring_nf

theorem phase_cut (a : u.Exact r) (hn : 1 ≤ n) (hw : Pack w)
    (h : ∀ q, ∃ m : ℕ, (m:ℝ)=d*w q) :
    d*(u.target*(∑ q, w q))+u.phi (d*(u.slope*(∑ q, w q)-invoice n e (derivatives n e u)))
      ≤ d*invoice n e (posted n e u) := by
  have v := vacancies a hw h
  have p := places a hn h
  let Z := feeSum (derivatives n e u) w
  rw [show d*(u.slope*(∑ q, w q)-invoice n e (derivatives n e u)) =
    d*(u.slope*(∑ q, w q)-Z) + -(d*(invoice n e (derivatives n e u)-Z)) by ring]
  have b := (u.subadd_phi a _ _).trans (add_le_add p v)
  unfold Z
  linarith only [b]

end
end Board.Grid
