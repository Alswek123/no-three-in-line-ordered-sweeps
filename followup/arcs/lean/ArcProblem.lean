import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Image

/-! Statement only. No dependence on any proof file. -/
namespace ArcLift

def eightFifths : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 7 ≤ p → 6*p ≤ n →
    ∀ S : Finset (ℕ × ℕ),
    (∀ a ∈ S, a.1 < n ∧ a.2 < n) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) ≠ ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1)) →
    (let R := S.image (fun a => ((a.1:ZMod p),(a.2:ZMod p)))
     ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c →
       (b.1-a.1)*(c.2-a.2) ≠ (b.2-a.2)*(c.1-a.1)) →
    5*S.card < 8*n

end ArcLift
