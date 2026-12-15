import DivBuild
import DivMod
import DivNormalize
import DivProjective

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff

/-- In the absence of divisibility the next possible weight is at least q+5. -/
theorem divisor_gap {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 3 ≤ n) (od : Odd n) (hq : 136*(2*n+2)^2+1 ≤ Fintype.card F+30*(2*n+2))
    (h : Odd (Fintype.card F)) (dim : finrank F V = 3)
    (no : ¬ n ∣ Fintype.card F) :
    ∀ k ∈ {k : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = (2*n+1)*Fintype.card F-n^2 ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = k}, Fintype.card F+5 ≤ k := by
  intro k hk
  obtain ⟨S,sz,rfl⟩ := projective_to_points dim hk
  apply Nat.le_of_not_lt
  intro t
  obtain ⟨A,B,l,H⟩ := (divisor_low hn od hq h S sz).2 t
  exact no (H.divisor (odd_char h) hn od)

/-- The minimum is exactly q+1 if and only if n divides the field order. -/
theorem divisor_projective {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 3 ≤ n) (od : Odd n) (hq : 136*(2*n+2)^2+1 ≤ Fintype.card F+30*(2*n+2))
    (h : Odd (Fintype.card F)) (dim : finrank F V = 3) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = (2*n+1)*Fintype.card F-n^2 ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = k} (Fintype.card F+1) ↔ n ∣ Fintype.card F := by
  constructor
  · intro g
    apply Classical.byContradiction
    intro no
    have bad := divisor_gap hn od hq h dim no _ g.1
    omega
  intro dvd
  apply projective_of_least dim
  refine ⟨additive_realize h od dvd,?_⟩
  rintro _ ⟨S,sz,rfl⟩
  exact (divisor_low hn od hq h S sz).1

end Larger.Inverse

end OddSecants
