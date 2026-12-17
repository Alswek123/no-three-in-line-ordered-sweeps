import AreaParity

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n t p q : ℕ}

namespace Remainder
variable [Fintype I] [Field F] [Fintype F]
variable {w : I → R} {v : I → F × F} {i j k : I} {c d : C}

def tint (w : I → R) := shade ∘ w

structure Mixed (w : I → R) (v : I → F × F) : Prop where
  odd : Odd (Fintype.card F)
  size : Fintype.card I = 4*Fintype.card F + 1
  sep : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (w i) (w j) (w k) = 0 →
          det (v i) (v j) (v k) ≠ 0

theorem mixed_of [Fact q.Prime] (hq : 3 ≤ q) (co : Nat.Coprime 4 q) (P : I → Point)
    (a : Avoid (4*q) P) (h : Fintype.card I = 4*q+1) :
    Mixed (red 4 P) (red q P) := by
  refine ⟨by rw [ZMod.card]; exact (Fact.out : q.Prime).odd_of_ne_two (by omega),
    by rwa [ZMod.card],?_⟩
  intro i j k ij ik jk hp hq
  apply a i j k ij ik jk
  rw [Nat.cast_mul]
  exact (Nat.isCoprime_iff_coprime.mpr co).mul_dvd ((vanishes 4 P i j k).mp hp)
    ((vanishes q P i j k).mp hq)

namespace Mixed
variable (m : Mixed w v)
include m

theorem small (S : Finset I) (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
    det (w i) (w j) (w k) = 0) : S.card ≤ Fintype.card F + 1 := by
  have u : Cap (fun i : S => v i.val) := by
    intro i j k ij ik jk
    exact m.sep _ _ _ (Subtype.val_injective.ne ij) (Subtype.val_injective.ne ik)
      (Subtype.val_injective.ne jk) (h _ i.property _ j.property _ k.property)
  simpa only [Fintype.card_coe] using u.bound m.odd

theorem color_bound (c : C) : (fiber (tint w) c).card ≤ Fintype.card F+1 := by
  apply m.small
  intro i hi j hj k hk
  exact together _ _ _ ((mem_fiber.mp hi).trans (mem_fiber.mp hj).symm)
    ((mem_fiber.mp hi).trans (mem_fiber.mp hk).symm)

theorem color_pair (ne : c ≠ d) :
    2*Fintype.card F ≤ (fiber (tint w) c).card + (fiber (tint w) d).card + 1 := by
  let S := (univ : Finset C) \ {c,d}
  have hs : S.card = 2 := by
    unfold S
    rw [card_sdiff (subset_univ _),card_univ,shade_size]
    simp [ne]
  have t := sum_le_sum (s:=S) (fun x _ => m.color_bound x)
  rw [sum_const,hs,smul_eq_mul] at t
  have r := sum_sdiff (subset_univ ({c,d} : Finset C)) (f:=fun x => (fiber (tint w) x).card)
  rw [total,m.size,sum_insert (by simp [ne]),sum_singleton] at r
  unfold S at t
  dsimp only at r
  omega

theorem active (c : C) : ∃ i, tint w i = c := by
  obtain ⟨d,_,hd⟩ := exists_mem_ne (s:=(univ : Finset C)) (by rw [card_univ,shade_size];decide) c
  have t := m.color_pair hd
  have u := m.color_bound d
  have r := odd_order m.odd
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (fiber (tint w) c).card by omega)
  exact ⟨i,mem_fiber.mp hi⟩

theorem cross {i j : I} (ij : i ≠ j) (he : v i = v j) : tint w i ≠ tint w j := by
  intro same
  obtain ⟨c,hc,all⟩ := forbid _ _ same
  obtain ⟨k,hk⟩ := m.active c
  have ik : i ≠ k := fun e => hc (hk.symm.trans (congrArg (tint w) e.symm))
  have jk : j ≠ k := fun e => hc (hk.symm.trans ((congrArg (tint w) e.symm).trans same.symm))
  exact m.sep _ _ _ ij ik jk (all _ hk) (by simp [det,he])

theorem forced {i j k : I} (ij : i ≠ j) (he : v i = v j)
    (ik : i ≠ k) (jk : j ≠ k) (a : tint w k = tint w i ∨ tint w k = tint w j) :
    det (w i) (w j) (w k) = 2 :=
  offset _ _ _ a (fun e => m.sep _ _ _ ij ik jk e (by simp [det,he]))

theorem crossing {i j : I} (ij : i ≠ j) (he : v i = v j) :
    (fiber (tint w) (tint w i)).card + (fiber (tint w) (tint w j)).card ≤ Fintype.card F+3 := by
  let G := group (tint w) (tint w i) (tint w j)
  let S := G \ {i,j}
  have z : {i,j} ⊆ G := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_group.mpr (Or.inl rfl),mem_group.mpr (Or.inr rfl)⟩
  have h (k : I) (hk : k ∈ S) : det (w i) (w j) (w k) = 2 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hk
    simp only [mem_insert,mem_singleton,not_or] at b
    exact m.forced ij he (Ne.symm b.1) (Ne.symm b.2) (mem_group.mp a)
  have ne := m.cross ij he
  have r := m.small S (fun _ ha _ hb _ hc => same_offset ne (h _ ha) (h _ hb) (h _ hc))
  unfold S at r
  rw [card_sdiff z,show G = group _ _ _ from rfl,group_card _ ne,show ({i,j} : Finset I).card = 2 by simp [ij]] at r
  omega

end Mixed
end Remainder

end LatticeAreas
