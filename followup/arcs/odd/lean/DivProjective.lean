import SplitStandard

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff

theorem projective_to_points {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {r k : ℕ} (d : finrank F V = 3)
    (g : k ∈ {k : ℕ | ∃ R : Finset (Finset (Projectivization F V)),
      (∀ L ∈ R, ∃ H : Submodule F V, finrank F H = 2 ∧
        ∀ p : Projectivization F V, p ∈ L ↔ p.submodule ≤ H) ∧
      R.card = r ∧
      (R.fold (· ∆ ·) ∅ id : Finset (Projectivization F V)).card = k}) :
    ∃ S : Finset (PG F), S.card=r ∧ (oddSecants S).card=k := by
  haveI : FiniteDimensional F V := .of_finrank_pos (by omega)
  let e := LinearEquiv.ofFinrankEq (R:=F) (Vec F) V ((vec_dim F).trans d.symm)
  obtain ⟨R,hL,hR,hk⟩ := g
  obtain ⟨S,rfl⟩ := transport_onto (projEquiv e) R
  have ok : ∀ L ∈ S, IsLine L := by
    simpa only [transport,forall_mem_image,← identify_line d e] using hL
  have hi : S.card=r := (transport_size _ S).symm.trans hR
  have t : (sumLines S).card=k := by
    rw [transport_fold,card_image_of_injective _ (projEquiv e).injective] at hk
    exact hk
  obtain ⟨T,rfl,z⟩ := coordinates S ok
  rw [duality] at t
  exact ⟨T,z.trans hi,t⟩

end Larger.Inverse

end OddSecants
