import SplitNormalize
import SplitSlope

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}
variable {D : Finset (PG F)}

omit [Fintype F] in
theorem centre_sum {U : Finset F} {m : F} (uc : U.card=3) (t : centre U m) :
    (3:F)*m=2*(∑ x ∈ U,x) := by
  let f := fun x : F => m-x
  have i : Function.Injective f := by
    intro x y e
    exact sub_right_injective e
  have a : U.image f=U := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ i])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact t.2 _ hx
  have e := sum_image (f:=fun x : F => x) (s:=U) i.injOn
  rw [a] at e
  change (∑ x ∈ U,x) = ∑ x ∈ U,(m-x) at e
  rw [sum_sub_distrib,sum_const,uc,nsmul_eq_mul,Nat.cast_ofNat] at e
  linear_combination -e

theorem Hub.characteristic (H : Hub A B l) (ht : (2:F) ≠ 0) : (3:F)=0 := by
  obtain ⟨C,D,G⟩ := H.normalize ht
  obtain ⟨U,V,rfl,rfl⟩ := chart_hub G ht
  have uc := G.ac
  have vc := G.bc
  rw [card_image_of_injective _ parab_inj] at uc
  rw [card_image_of_injective _ direction_inj] at vc
  have e (m : F) (hm : m ∈ V) : centre U m := by
    apply (sign_iff ht U m).mp
    intro b
    have w := pencil_in G.col (by rw [G.bc];decide) (mem_image_of_mem direction hm)
    have n : infinity F ≠ affine (some m,b) := by
      intro r
      obtain ⟨v,z⟩ := aff_point (some m,b)
      exact infinity_inl v (r.symm ▸ z)
    exact G.sign (w (by rw [mem_line,inc_swap];simp [direction])) n
  obtain ⟨m,hm,n,hn,ne⟩ := one_lt_card.mp (show 1 < V.card by omega)
  apply (mul_eq_zero.mp (show (3:F)*(m-n)=0 by
    rw [mul_sub,centre_sum uc (e m hm),centre_sum uc (e n hn),sub_self])).resolve_right
  exact sub_ne_zero.mpr ne

end Larger.Inverse

end OddSecants
