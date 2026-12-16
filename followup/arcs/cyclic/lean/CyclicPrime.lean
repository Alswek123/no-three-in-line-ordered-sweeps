import CyclicQuadratic
import CyclicSquare

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


variable {p : ℕ} [Fact p.Prime]
theorem no_prime_graph (hp : 3 ≤ p)
    (f : ZMod p → ZMod p) (h : Avoids f) (hf : Function.Injective f) : False :=
  Row.Free.not_inj (f:=f) h (by
    rw [ZMod.card]; exact (Fact.out : p.Prime).odd_of_ne_two (by omega)) hf

theorem no_square (hp : 5 ≤ p) : ¬ ExistsGraph (p*p) :=
  no_square_aux hp (no_prime_graph (by omega))

theorem no_odd_perm (hp : 3 ≤ p) : ¬ ZeroCase p := by
  rintro ⟨f,h⟩
  exact no_prime_graph hp f h f.injective

end CyclicTriples
