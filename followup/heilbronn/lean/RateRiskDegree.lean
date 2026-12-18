import RateRiskFibre
import RateDegree

namespace Heil.RateRisk
open Finset
variable {n B R : ℕ} {v : Site n} {U : Finset (Site n × Site n)}

theorem degree_of (hBR : B ≤ R) (hu : U ⊆ badPairs B v)
    (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ R < height v p.1 ∧ R < height v p.2) :
    Heil.Rate.degree U :=
  fun _ hs S ht => touches_card S hBR (hs.trans hu) (fun _ hp => hh _ (hs hp)) ht

end Heil.RateRisk
