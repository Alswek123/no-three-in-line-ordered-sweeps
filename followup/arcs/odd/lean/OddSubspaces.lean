import OddEquivalence

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem mem_transport {A B : Type*} (e : A ≃ B) (x : A) (s : Finset A) :
    e x ∈ s.image e ↔ x ∈ s := by simp [mem_image]

theorem identify_line (d : finrank F V = 3) (e : Vec F ≃ₗ[F] V)
    (L : Finset (PG F)) :
    IsLine L ↔ ∃ H : Submodule F V, finrank F H = 2 ∧
      ∀ p : Projectivization F V, p ∈ L.image (projEquiv e) ↔ p.submodule ≤ H := by
  constructor
  · rintro ⟨u,hu,h⟩
    let l : Dual F V := (dotForm u).comp e.symm.toLinearMap
    have hl : l ≠ 0 := by
      intro z
      apply dotForm_ne hu
      apply LinearMap.ext
      intro v
      have hv := LinearMap.congr_fun z (e v)
      simpa [l] using hv
    refine ⟨LinearMap.ker l,(ker_description d _).mpr ⟨l,hl,rfl⟩,?_⟩
    intro p
    obtain ⟨x,rfl⟩ := (projEquiv e).surjective p
    rw [mem_transport,subspace,LinearMap.mem_ker]
    simpa [l,dotForm,subspace] using h x
  rintro ⟨H,hH,h⟩
  obtain ⟨l,hl,rfl⟩ := (ker_description d H).mp hH
  obtain ⟨u,hu⟩ := exists_dotForm (l.comp e.toLinearMap)
  have hn : u ≠ 0 := by
    intro z
    apply hl
    apply LinearMap.ext
    intro v
    have hv := LinearMap.congr_fun hu (e.symm v)
    simpa [dotForm,pairing,z] using hv.symm
  refine ⟨u,hn,fun p => ?_⟩
  have hp := h (projEquiv e p)
  rw [mem_transport] at hp
  rw [hp,subspace,LinearMap.mem_ker]
  change _ ↔ dotForm u (rep p) = 0
  rw [hu]
  rfl

variable {α β : Type*}

def transport (e : α ≃ β) (R : Finset (Finset α)) :
    Finset (Finset β) := R.image (image (⇑e))

theorem image_injective (e : α ≃ β) :
    Function.Injective (image (⇑e) : Finset α → Finset β) :=
  Finset.image_injective e.injective

theorem transport_size (e : α ≃ β) (R : Finset (Finset α)) :
    (transport e R).card = R.card := card_image_of_injective _ (image_injective e)

theorem transport_onto (e : α ≃ β) : Function.Surjective (transport e) := by
  intro S
  refine ⟨transport e.symm S,?_⟩
  unfold transport
  rw [image_image]
  have inv : (image (⇑e) ∘ image (⇑e.symm) : Finset β → Finset β) = id := by
    funext L
    simp [Function.comp_apply,image_image]
  rw [inv,image_id]

theorem transport_fold [DecidableEq α] (e : α ≃ β) (R : Finset (Finset α)) :
    (transport e R).fold (@symmDiff (Finset β) _ _) (∅ : Finset β) id = (R.fold (@symmDiff (Finset α) _ _) (∅ : Finset α) id).image e := by
  induction R using Finset.induction_on with
  | empty => simp [transport]
  | @insert L R h ih =>
    have n : L.image e ∉ transport e R := by
      intro hin
      obtain ⟨B,hB,q⟩ := mem_image.mp hin
      exact h (image_injective e q ▸ hB)
    rw [transport,image_insert,← transport,fold_insert n,fold_insert h,ih,
      image_symmDiff _ _ e.injective,id_eq,id_eq]

end OddSecants
