import LargeSeparate

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

theorem finite_drop {V W A : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (S : Submodule K V) [FiniteDimensional K S]
    (f : V →ₗ[K] W) (g : A →ₗ[K] W) (h : ∀ x ∈ S, ∃ a, g a = f x) :
    finrank K S ≤ finrank K (S ⊓ LinearMap.ker f : Submodule K V) + finrank K A := by
  let hmap := f.domRestrict S
  have hu : finrank K (LinearMap.range hmap) ≤ finrank K A := by
    apply in_image_bound _ g
    rintro _ ⟨x,rfl⟩
    exact h x x.property
  have hker : finrank K (LinearMap.ker hmap) =
      finrank K (S ⊓ LinearMap.ker f : Submodule K V) := by
    let j := S.subtype.domRestrict (LinearMap.ker hmap)
    have ji : Function.Injective j :=
      S.subtype_injective.comp (LinearMap.ker hmap).subtype_injective
    rw [← LinearMap.finrank_range_of_inj ji]
    have he : LinearMap.range j = S ⊓ LinearMap.ker f := by
      change LinearMap.range (S.subtype.comp (LinearMap.ker hmap).subtype) = _
      rw [LinearMap.range_comp,Submodule.range_subtype]
      unfold hmap
      rw [LinearMap.ker_domRestrict,Submodule.map_comap_eq,Submodule.range_subtype]
    rw [he]
  have := LinearMap.finrank_range_add_finrank_ker hmap
  omega

theorem add_free {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (S T : Submodule K V) [FiniteDimensional K S] [FiniteDimensional K T]
    (g : W →ₗ[K] V) (hs : S ≤ T) (hr : ∀ w, g w ∈ T)
    (hin : ∀ w, g w ∈ S → w = 0) :
    finrank K S + finrank K W ≤ finrank K T := by
  have hi : Function.Injective g := (injective_iff_map_eq_zero g).mpr
    fun w h => hin w (by rw [h];exact S.zero_mem)
  have he : S ⊓ LinearMap.range g = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨h,w,rfl⟩
    rw [hin w h,map_zero]
    exact Submodule.zero_mem _
  have hm : S ⊔ LinearMap.range g ≤ T := sup_le hs (LinearMap.range_le_iff_comap.mpr
    (by apply top_unique;intro w _;exact hr w))
  have e := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.range g)
  rw [he,LinearMap.finrank_range_of_inj hi] at e
  simpa [← e] using Submodule.finrank_mono hm

variable (s : Finset (K × K)) (a : K × K → ℕ) (n : ℕ)

theorem vanish_empty : vanish ∅ a n = plane K n := by
  ext1
  simp [mem_vanish]

theorem vanish_lower :
    tri n ≤ finrank K (vanish s a n) + ∑ z ∈ s,tri (a z) := by
  induction s using Finset.induction_on with
  | empty => rw [vanish_empty,plane_rank,sum_empty,add_zero]
  | @insert z s hz ih =>
    let q := (fat z (a z)).mkQ
    have hw : finrank K (vanish s a n) ≤
        finrank K (vanish s a n ⊓ fat z (a z) : Submodule K (Bi K)) + tri (a z) := by
      have h := finite_drop (V:=Bi K) (W:=Bi K ⧸ fat z (a z)) (A:=plane K (a z))
        (vanish s a n) q (q.domRestrict (plane K (a z)))
      rw [show LinearMap.ker q = fat z (a z) from Submodule.ker_mkQ _,plane_rank] at h
      apply h
      intro p _
      obtain ⟨r,hr,hpr⟩ := representative z (a z) p
      refine ⟨⟨r,hr⟩,Eq.symm ?_⟩
      exact (Submodule.Quotient.eq _).mpr hpr
    rw [vanish_insert,sum_insert hz]
    omega

theorem vanish_upper [Infinite K] (h : ∑ z ∈ s,a z ≤ n) :
    finrank K (vanish s a n) + ∑ z ∈ s,tri (a z) ≤ tri n := by
  induction s using Finset.induction_on with
  | empty => rw [vanish_empty,plane_rank,sum_empty,add_zero]
  | @insert z s hz ih =>
    rw [sum_insert hz] at h ⊢
    specialize ih (by omega)
    have hd : vanish (insert z s) a n ≤ vanish s a n := by rw [vanish_insert]; exact inf_le_left
    have he := add_free (V:=Bi K) (W:=plane K (a z)) _ _
      (timesBi (barrier s a z) (a z)) hd
    have hr (w : plane K (a z)) : barrier s a z * w.val ∈ vanish s a n := by
      refine ⟨plane_mem.mpr ?_,fun x hx => (barrier_thick s a z hx).mul_right _⟩
      rcases plane_mem.mp w.property with hw|hw
      · exact Or.inl (by rw [hw,mul_zero])
      have := barrier_deg s a z
      exact Or.inr ((td_mul_le _ _).trans_lt (by omega))
    have hin (w : plane K (a z)) :
        barrier s a z * w.val ∈ vanish (insert z s) a n → w=0 := by
      intro hv
      exact Subtype.ext (((hv.2 z (mem_insert_self ..)).of_mul
        (barrier_nonzero s a hz)).zero w.property)
    specialize he hr hin
    rw [plane_rank] at he
    omega

end Larger

end OddSecants
