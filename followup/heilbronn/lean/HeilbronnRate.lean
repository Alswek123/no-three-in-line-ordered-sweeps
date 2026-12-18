import Chosen
import RateGeoBoard
import RateGeoNear
import RateMomCross
import RateGrowth

/-! Uniform logarithmic lower bound on the n by n lattice. -/
namespace Heil
open Filter Finset
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

lemma rate_parameters (H : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      0 < n ∧
      1001/(1000*(n:ℝ)) ≤ (n:ℝ)^(-1/200:ℝ) ∧
      (n:ℝ)^(-1/200:ℝ) ≤ (1/10^10)/4 ∧
      H ≤ ⌊(n:ℝ)^(1/6:ℝ)⌋₊ ∧
      (⌊(n:ℝ)^(1/6:ℝ)⌋₊ : ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
  have pos (r : ℝ) (h : 0 < r) :
      Tendsto (fun n : ℕ => (n:ℝ)^r) atTop atTop :=
    (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop
  have down : Tendsto (fun n : ℕ => (n:ℝ)^(-1/200:ℝ)) atTop (𝓝 0) := by
    rw [show (-1/200:ℝ) = -(1/200:ℝ) by ring]
    exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/200:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (pos (199/200) (by norm_num)).eventually (eventually_ge_atTop 2),
    down.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < (1/10^10)/4)),
    (pos (1/6) (by norm_num)).eventually (eventually_ge_atTop (H:ℝ))] with n hn h₁ h₂ h₃
  have h : (0:ℝ) < n := by positivity
  have h' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨hn,?_,h₂,Nat.le_floor h₃,?_⟩
  · rw [div_le_iff₀ (by positivity), mul_left_comm]
    have e : (n:ℝ)^(-1/200:ℝ) * n = (n:ℝ)^(199/200:ℝ) := by
      rw [show (199/200:ℝ) = -1/200 + 1 by ring,Real.rpow_add h, Real.rpow_one]
    rw [e]
    linarith only [h₁]
  · exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le h' (by norm_num))


/-- The threshold depends on n and the existence proof is uniform in the side length. -/
theorem rate_safe :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Site n), n ≤ S.card ∧ Safe ⌊Real.log n / 8⌋₊ S := by
  let H : ℕ := 10^60
  filter_upwards [rate_parameters H,Board.eventually_rateLineRoom,Rate.eventually_room H,
    Rate.eventually_cutRoom H,Risk.eventually_rate_nearRoom Risk.crudeFactor,
    Mom.eventually_board_cross_rate H] with n prm lines room cut near cross
  obtain ⟨hn,hb,hδ,hr,hu⟩ := prm
  let c : Board n := {
    B := ⌊Real.log n / 8⌋₊, R := ⌊(n:ℝ)^(1/6:ℝ)⌋₊, H := H, m := 1001/(1000*(n:ℝ)),
    β := (n:ℝ)^(-1/200:ℝ), δ := 1/10^10, pos := by positivity
    start := hb, fine := hδ, tiny := rfl }
  obtain ⟨E,P⟩ := c.scan.sample
  obtain ⟨z,hz⟩ := Risk.finish (d:=c.scan) P hn rfl
    (Rate.growth (c:=c) P rfl rfl hr (Risk.rate_B_le_R hn) room cut)
    (Risk.board_near (c:=c) P rfl hu near)
    (Board.rate_line_loss (c:=c) lines rfl rfl rfl P)
    (cross c E P rfl rfl rfl rfl rfl)
  exact ⟨_,hz,Board.safe (c:=c) z hr⟩

theorem log_grid_existence :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (Fin n × Fin n), S.card = n ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
        Real.log n / 8 < ((area i j k).natAbs : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 rate_safe
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨S,hc,hs⟩ := hN n hn
  obtain ⟨T,ht,e⟩ := exists_subset_card_eq hc
  refine ⟨T,e,?_⟩
  intro i hi j hj k hk ij ik jk
  have g := hs i (ht hi) j (ht hj) k (ht hk) ij ik jk
  exact lt_of_not_ge fun le => not_le.mpr g (Nat.le_floor le)

theorem score_log_eighth :
    ∀ᶠ n : ℕ in atTop, Real.log n / 8 < (score n : ℝ) := by
  filter_upwards [rate_safe, eventually_gt_atTop (2:ℕ)] with n h hn
  obtain ⟨S,hc,hs⟩ := h
  exact lt_of_not_ge fun le => not_le.mpr (hs.lt_score hn hc) (Nat.le_floor le)

theorem score_rate_ratio :
    ∀ᶠ n : ℕ in atTop, (1:ℝ)/8 < (score n : ℝ)/Real.log n := by
  filter_upwards [score_log_eighth,eventually_gt_atTop (1:ℕ)] with n g h
  have pos := Real.log_pos (show (1:ℝ) < n by exact_mod_cast h)
  rw [lt_div_iff₀ pos]
  linarith

/-- Divergence obtained directly from the rate theorem. -/
theorem score_tendsto_of_rate : Tendsto score atTop atTop := by
  have log : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro B
  filter_upwards [score_log_eighth, log.eventually (eventually_ge_atTop (8 * (B:ℝ)))] with n h e
  have k : (B:ℝ) ≤ score n := by linarith
  exact_mod_cast k

theorem finite_fibres_of_rate (B : ℕ) : Set.Finite {n : ℕ | score n = B} :=
  finite_score_of_tendsto score_tendsto_of_rate B

end
end Heil
