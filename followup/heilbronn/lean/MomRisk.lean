import MomPair
import RiskException

namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {Ω : Type*} {n B H K : ℕ} {v : Site n} {U : Finset (Site n × Site n)}
variable {X Y : Site n → Ω → ℝ} {m β C D : ℝ}
variable {E : (Ω → ℝ) → ℝ} {Z : Ω → ℝ}

theorem risk_moment (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (T : Trials X Y m β) (hβ : β ≤ 1) (hn : m * n ≤ 2) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : U ⊆ badPairs B v)
    (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ H < height p.1 p.2)
    (joint : ∀ s : Finset (Site n × Bool), Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s → (∀ j ∈ s, j.1 ≠ v) →
      s.card ≤ K * 2 → E (fun ω => Z ω * ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * C)
    (sharp : ∀ s : Finset (Site n × Bool), Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s → (∀ j ∈ s, j.1 ≠ v) →
      s.card ≤ K * 2 → separated (Risk.close H) v (s.image Prod.fst) →
      E (fun ω => Z ω * ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * D)
    : E (fun ω => Z ω * (∑ p ∈ U, X p.1 ω * Y p.2 ω) ^ K) ≤
      estimate (U.card * m ^ 2 + Risk.allowance B H K) (Risk.allowance B H K) C D K := by
  refine pair_moment P hZ T hβ (Risk.allowance_nonneg _ _ _) hC hD ?_ ?_ ?_ joint sharp
    (Risk.exceptional K T.hm hn hu hh)
  · intro i
    simp [Risk.close, height, dist, gap]
  · intro i j h
    rw [Risk.close, geo_height_comm]
    exact h
  · rintro ⟨i,j⟩ h
    exact Risk.distinct (hu h)

end
end Heil.Mom
