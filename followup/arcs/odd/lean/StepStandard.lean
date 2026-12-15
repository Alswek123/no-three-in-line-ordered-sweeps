import StepLines

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
/-- The minimum in the projective plane over any finite field of odd order.
It includes both the matching construction and the lower bound. -/
theorem staircase_projective {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {t b : ℕ} (ht : 2 ≤ t) (even : Even t) (hb : b ≤ t)
    (hq : 136*t^2+1 ≤ Fintype.card F+30*t)
    (h : Odd (Fintype.card F)) (d : finrank F V = 3) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = (t+1)*(Fintype.card F+1-t)-2*b ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = k}
      (Fintype.card F+1-t+2*b) := by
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
  · obtain ⟨R,hl,hr,hc⟩ := (least_lines ht hq h even hb).1
    exact ⟨transport (projEquiv e) R,(ok R).mpr hl,
      (transport_size _ _).trans hr,(eq R).trans hc⟩
  rintro k ⟨R,hL,hR,hk⟩
  obtain ⟨S,rfl⟩ := transport_onto (projEquiv e) R
  exact (least_lines ht hq h even hb).2 ⟨S,(ok S).mp hL,(transport_size _ S).symm.trans hR,
    (eq S).symm.trans hk⟩
end Larger.Inverse

end OddSecants
