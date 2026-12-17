import CGridBoth
/-! Necessary modular supersaturation at the conjectured checkerboard coefficient. -/
namespace TorusCount
open TorusSix Finset Prellberg
noncomputable section
open scoped Classical
variable {p a q r L d h n m k : ℕ} {e : ℤ} {S : Board}

/-- A board at mass within δ n of the middle root has many *distinct*
ordered residue pairs on modular triples, simultaneously for every listed
modulus. At length m we require odd m. The length 2m is always tested.
Only four line families on the physical board are used. -/
theorem four_targets :
    ∃ z : ℝ, middleRoot z ∧ ∀ L : ℕ, 0 < L → ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ n > T, ∀ m : ℕ,
      n ≤ L*m → (m:ℝ) ≤ (z - 1/L)*n → ∀ e : ℤ, (e=0 ∨ e=1) →
      ∀ S : Board, S ⊆ cells n e → Rectangle.lines S →
      (z-δ)*n ≤ S.card →
      (m%2=1 → n^(2*k-1) < (bad m m (support m S)).card^k) ∧
        n^(2*k-1) < (bad (2*m) (2*m) (support (2*m) S)).card^k := by
  obtain ⟨o⟩ := Board.rootExists
  refine ⟨Board.alpha o,root_order o,?_⟩
  intro L hL
  obtain ⟨q,hc⟩ := choice L
  have hq : 0 < q := by have := hc.room;omega
  refine ⟨1/q,by positivity,?_⟩
  intro k hk
  refine ⟨start L q k,?_⟩
  intro n hn m low hw e he S sub ok hs
  apply near_both o hc hL hk hn low hw he sub ok
  unfold near
  rw [sub_mul,one_div,inv_mul_eq_div] at hs
  linarith only [hs]

/-- The same statement for sets with no collinear triple in the integer
plane. The conclusion uses the cyclic cosets of each square torus. -/
theorem checkerboard_targets :
    ∃ z : ℝ, middleRoot z ∧ ∀ L : ℕ, 0 < L → ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ n > T, ∀ m : ℕ,
      n ≤ L*m → (m:ℝ) ≤ (z - 1/L)*n → ∀ e : ℤ, (e=0 ∨ e=1) →
      ∀ S : Finset (ℤ × ℤ), S ⊆ cells n e → Conic.noThree S →
      (z-δ)*n ≤ S.card →
      (m%2=1 → n^(2*k-1) < (bad m m (support m S)).card^k) ∧
        n^(2*k-1) < (bad (2*m) (2*m) (support (2*m) S)).card^k := by
  obtain ⟨z,hz,hu⟩ := four_targets
  refine ⟨z,hz,?_⟩
  intro L hL
  obtain ⟨δ,hd,h⟩ := hu L hL
  refine ⟨δ,hd,?_⟩
  intro k hk
  obtain ⟨T,ht⟩ := h k hk
  exact ⟨T,fun n hn m hm hw e he S sub ok => ht n hn m hm hw e he S sub (Rectangle.of_no_three ok)⟩

end
end TorusCount
