import OddSubspaces

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff

/-- Conjecture 11 in terms of Mathlib's Projectivization, without
reference to the concrete coordinate system. A line is the set of
projective points contained in a two-dimensional subspace. -/
theorem BBFT11_projective {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    (h : Odd (Fintype.card F)) (d : finrank F V = 3) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = Fintype.card F + 2 ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = k}
      (2*Fintype.card F-2) := by
  haveI : FiniteDimensional F V := .of_finrank_pos (by omega)
  let e := LinearEquiv.ofFinrankEq (R:=F) (Vec F) V ((vec_dim F).trans d.symm)
  have ok (R : Finset (Finset (PG F))) :
      (∀ L ∈ transport (projEquiv e) R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ↔
        ∀ L ∈ R, IsLine L := by
    simp only [transport,forall_mem_image,← identify_line d e]
  have eq (R : Finset (Finset (PG F))) :
      ((transport (projEquiv e) R).fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card =
        (sumLines R).card := by
    rw [transport_fold,card_image_of_injective _ (projEquiv e).injective]
    rfl
  constructor
  · obtain ⟨R,hl,hr,hc⟩ := (BBFT11 h).1
    exact ⟨transport (projEquiv e) R,(ok R).mpr hl,
      (transport_size _ _).trans hr,(eq R).trans hc⟩
  rintro k ⟨R,hL,hR,hk⟩
  obtain ⟨S,rfl⟩ := transport_onto (projEquiv e) R
  exact (BBFT11 h).2 ⟨S,(ok S).mp hL,(transport_size _ S).symm.trans hR,
    (eq S).symm.trans hk⟩

end OddSecants
