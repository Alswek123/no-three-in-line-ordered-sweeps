import LargeMinimum
import OddStandard

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

open scoped symmDiff

/-- The minimum in the projective plane over any finite field of odd order.
It includes both the matching construction and the lower bound. -/
theorem growing_projective {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {a : ℕ} (ha : 1 ≤ a) (hq : 34*a^2+52*a+21 ≤ Fintype.card F)
    (h : Odd (Fintype.card F)) (d : finrank F V = 3) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = Fintype.card F + 1 + a ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = k}
      ((a+1)*(Fintype.card F+1)-a*(a+3)) := by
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
  · obtain ⟨R,hl,hr,hc⟩ := (least_lines ha hq h).1
    exact ⟨transport (projEquiv e) R,(ok R).mpr hl,
      (transport_size _ _).trans hr,(eq R).trans hc⟩
  rintro k ⟨R,hL,hR,hk⟩
  obtain ⟨S,rfl⟩ := transport_onto (projEquiv e) R
  exact (least_lines ha hq h).2 ⟨S,(ok S).mp hL,(transport_size _ S).symm.trans hR,
    (eq S).symm.trans hk⟩

theorem q_plus_three {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    (hq : 261 ≤ Fintype.card F) (h : Odd (Fintype.card F)) (d : finrank F V = 3) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = Fintype.card F + 3 ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = k}
      (3*Fintype.card F-7) := by
  have g := growing_projective (a:=2) (by decide) hq h d
  rw [show (2+1)*(Fintype.card F+1)-2*(2+3) = 3*Fintype.card F-7 by omega] at g
  exact g

theorem q_plus_four {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    (hq : 483 ≤ Fintype.card F) (h : Odd (Fintype.card F)) (d : finrank F V = 3) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = Fintype.card F + 4 ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = k}
      (4*Fintype.card F-14) := by
  have g := growing_projective (a:=3) (by decide) hq h d
  rw [show (3+1)*(Fintype.card F+1)-3*(3+3) = 4*Fintype.card F-14 by omega] at g
  exact g

end Larger

end OddSecants
