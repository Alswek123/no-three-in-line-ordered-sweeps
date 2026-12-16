import CyclicPrime
import CyclicConic
import CyclicPencil

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


variable {F K : Type*} [Field F] [Field K] [Fintype F] [Fintype K]
variable {f : F × K → F × K}
namespace Separated
variable (h : Separated (west f) (east f))
include h

omit [Fintype F] [Fintype K] in
theorem free_row (a : F) : Row.Free (fun i => (f (a,i)).2) := by
  intro i j k ij ik jk
  exact h (a,i) (a,j) (a,k) (by simp [ij]) (by simp [ik]) (by simp [jk])
    (by simp [det,west])

theorem cap_line (l : AffLine F) :
    Cap (fun i : ↥(affThrough (west f) l) => east f i.val) := by
  intro i j k ij ik jk
  apply h i.val j.val k.val (fun e => ij (Subtype.ext e))
    (fun e => ik (Subtype.ext e)) (fun e => jk (Subtype.ext e))
  exact det_line (v:=west f) (l:=l) (i:=i.val) (j:=j.val) (k:=k.val)
    (mem_aff.mp i.property) (mem_aff.mp j.property) (mem_aff.mp k.property)

theorem conic_contradiction (odd : Odd (Fintype.card K))
    (big : 4*Fintype.card F < Fintype.card K + 1)
    (nd : ¬ Fintype.card F ∣ Fintype.card K) : False := by
  obtain ⟨l,hl⟩ := large_line (west f) (Fintype.card_prod _ _) nd
  let S := affThrough (west f) l
  let v := fun i : ↥S => east f i.val
  have cap : Cap v := h.cap_line l
  have eq : Fintype.card ↥S = Fintype.card K+1 := by
    have b := cap.bound odd
    have m : Fintype.card K < Fintype.card ↥S := by rw [Fintype.card_coe];exact hl
    omega
  have arc := cap.arc odd eq
  obtain ⟨T,inj,on⟩ := arc.conic odd
  have size : 4*Fintype.card F < S.card := by rw [← Fintype.card_coe,eq];exact big
  obtain ⟨x,many⟩ := fibre_large Prod.fst size
  let C := S.filter fun i => i.1 = x
  let D := C.image Prod.snd
  have hh : 4 < D.card := by
    have u : Set.InjOn Prod.snd (↑C : Set (F × K)) := by
      intro i hi j hj e
      exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e
    rw [show D = C.image Prod.snd from rfl,card_image_of_injOn u]
    exact many
  obtain ⟨A,B,L,ha,g⟩ := (h.free_row x).quadratic odd
  have share (t : K) (ht : t ∈ D) :
      parabEq (T (Oval.liftPt (t,A*t^2+B*t+L))) := by
    obtain ⟨⟨x',y⟩,hm,he⟩ := mem_image.mp ht
    obtain ⟨m,n⟩ := mem_filter.mp hm
    change x' = x at n
    change y = t at he
    subst x' y
    rw [← g]
    exact on ⟨(x,t),m⟩
  have all := conic_five T inj ha hh share
  have u : Function.Injective (fun i => (v i).1) := by
    intro i j e
    apply arc.inj
    apply Prod.ext e
    rw [all _ (on i),all _ (on j)]
    rw [show (v i).1 = (v j).1 from e]
  have b := Fintype.card_le_of_injective _ u
  omega
end Separated

theorem no_long_product {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (pq : p < q) (big : 4*p < q+1) : ¬ ExistsGraph (p*q) := by
  intro g
  have pp : p.Prime := Fact.out
  have qp : q.Prime := Fact.out
  obtain ⟨f,H⟩ := crt_graph ((Nat.coprime_primes pp qp).mpr pq.ne) g
  apply H.conic_contradiction
  · rw [ZMod.card]
    exact qp.odd_of_ne_two (by have := pp.two_le;omega)
  · rwa [ZMod.card,ZMod.card]
  rw [ZMod.card,ZMod.card,Nat.prime_dvd_prime_iff_eq pp qp]
  exact pq.ne

end CyclicTriples
