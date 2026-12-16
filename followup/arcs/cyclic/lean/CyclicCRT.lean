import CyclicPair
import CyclicDown

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


variable {F K : Type*} [Field F] [Field K]
def west (f : F × K → F × K) (i : F × K) : F × F := (i.1,(f i).1)
def east (f : F × K → F × K) (i : F × K) : K × K := (i.2,(f i).2)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem crt_graph (cop : p.Coprime q) (g : ExistsGraph (p*q)) :
    ∃ f : ZMod p × ZMod q → ZMod p × ZMod q, Separated (west f) (east f) := by
  obtain ⟨a,h⟩ := g
  let e := ZMod.chineseRemainder cop
  let f := fun x => e (a (e.symm x))
  refine ⟨f,?_⟩
  intro i j k ij ik jk hp hq
  apply h (e.symm i) (e.symm j) (e.symm k) (e.symm.injective.ne ij)
    (e.symm.injective.ne ik) (e.symm.injective.ne jk)
  apply e.injective
  simp only [det,map_sub,map_mul,map_zero,RingEquiv.apply_symm_apply]
  exact Prod.ext hp hq

theorem no_product (p5 : 5 ≤ p) (pq : p < q) : ¬ ExistsGraph (p*q) := by
  intro g
  have cop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr pq.ne
  obtain ⟨f,H⟩ := crt_graph cop g
  exact separated_false H (Fintype.card_prod _ _) (by rwa [ZMod.card])
    (by rwa [ZMod.card,ZMod.card])

end CyclicTriples
