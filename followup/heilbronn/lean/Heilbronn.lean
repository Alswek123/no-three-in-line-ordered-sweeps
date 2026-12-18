import Chosen
import GeoBoard
import RiskAssembly
import MomCross

/-!
Discrete Heilbronn problem on the prescribed square grid.
The threshold is fixed before the side length tends to infinity.
-/
namespace Heil
open Filter Finset
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

lemma eventually_parameters (H : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      0 < n ∧
      1001/(1000*(n:ℝ)) ≤ (n:ℝ)^(-1/10:ℝ) ∧
      (n:ℝ)^(-1/10:ℝ) ≤ (1/10^10)/4 ∧
      H ≤ ⌊(n:ℝ)^(1/6:ℝ)⌋₊ ∧
      (⌊(n:ℝ)^(1/6:ℝ)⌋₊ : ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
  have pos (r : ℝ) (h : 0 < r) :
      Tendsto (fun n : ℕ => (n:ℝ)^r) atTop atTop :=
    (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop
  have down : Tendsto (fun n : ℕ => (n:ℝ)^(-1/10:ℝ)) atTop (𝓝 0) := by
    rw [show (-1/10:ℝ) = -(1/10:ℝ) by ring]
    exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/10:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (pos (9/10) (by norm_num)).eventually (eventually_ge_atTop 2),
    down.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < (1/10^10)/4)),
    (pos (1/6) (by norm_num)).eventually (eventually_ge_atTop (H:ℝ))] with n hn h₁ h₂ h₃
  have h : (0:ℝ) < n := by positivity
  have h' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨hn,?_,h₂,Nat.le_floor h₃,?_⟩
  · rw [div_le_iff₀ (by positivity), mul_left_comm]
    have e : (n:ℝ)^(-1/10:ℝ) * n = (n:ℝ)^(9/10:ℝ) := by
      rw [show (9/10:ℝ) = -1/10 + 1 by ring,Real.rpow_add h, Real.rpow_one]
    rw [e]
    linarith only [h₁]
  · exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le h' (by norm_num))

theorem eventually_safe (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Site n), n ≤ S.card ∧ Safe B S := by
  let H : ℕ := 10^60
  filter_upwards [eventually_parameters H, Board.eventually_lineRoom,
    Risk.eventually_room B H, Mom.eventually_required B H (1/10^10)] with n prm lines risk cross
  obtain ⟨hn,hb,hδ,hr,hu⟩ := prm
  let c : Board n := {
    B := B, R := ⌊(n:ℝ)^(1/6:ℝ)⌋₊, H := H, m := 1001/(1000*(n:ℝ)),
    β := (n:ℝ)^(-1/10:ℝ), δ := 1/10^10, pos := by positivity
    start := hb, fine := hδ, tiny := rfl }
  obtain ⟨E,P⟩ := c.scan.sample
  obtain ⟨z,hz⟩ := Risk.board_finish (c:=c) P hn rfl rfl hr hu risk
    (Board.line_loss (c:=c) lines rfl rfl rfl P)
    (Mom.board_cross (c:=c) P rfl rfl rfl cross)
  exact ⟨_,hz,Board.safe z hr⟩

/-- Explicit quantifiers, including the full determinant test on all ordered distinct triples. -/
theorem grid_existence :
    ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (Fin n × Fin n), S.card = n ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
        B < (area i j k).natAbs := by
  intro B
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_safe B)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨S,hc,hs⟩ := hN n hn
  obtain ⟨T,ht,e⟩ := exists_subset_card_eq hc
  exact ⟨T,e,hs.subset ht⟩

theorem score_tendsto : Tendsto score atTop atTop :=
  tendsto_score_of_safe eventually_safe

theorem finite_fibres (B : ℕ) : Set.Finite {n : ℕ | score n = B} :=
  finite_score_of_tendsto score_tendsto B

theorem no_recurrence : ¬ ∃ B : ℕ, Set.Infinite {n : ℕ | 3 ≤ n ∧ score n = B} := by
  rintro ⟨B,h⟩
  exact h ((finite_fibres B).subset fun _ hn => hn.2)

end
end Heil
