import AreaRepetitions

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

lemma rep_mem [Fintype I] {f : I → K} {i j : I} (h : (i,j) ∈ reps f) :
    i ≠ j ∧ f i = f j := (mem_filter.mp h).2

namespace Remainder
variable [Fintype I] [Field F] [Fintype F]
variable {w : I → R} {v : I → F × F} {i j k : I} {c d : C}

namespace Mixed
variable (a : Mixed w v)
include a

theorem same_ink (e : tint w i = tint w j) (h : v i = v j) : i = j :=
  Classical.byContradiction (fun ne => a.cross ne h e)

theorem no_second {r s : I} (ij : i ≠ j) (ef : v i = v j)
    (rs : r ≠ s) (eg : v r = v s)
    (ci : tint w i = tint w r) (cj : tint w j = tint w s)
    (u : 3 ≤ (fiber (tint w) (tint w i)).card) : i = r := by
  by_contra ir
  have h1 := a.cross ij ef
  have jr : j ≠ r := fun e => h1 (ci.trans (congrArg (tint w) e.symm))
  obtain ⟨z,hz,hn⟩ := not_subset.mp (show ¬fiber (tint w) (tint w i) ⊆ {i,r} by
    intro e
    have l := card_le_card e
    rw [show ({i,r} : Finset I).card = 2 by simp [ir]] at l
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hn
  have cz : tint w z = tint w i := mem_fiber.mp hz
  have jz : j ≠ z := fun e => h1 (cz.symm.trans (congrArg (tint w) e.symm))
  have sz : s ≠ z := fun e => h1 (cz.symm.trans ((congrArg (tint w) e.symm).trans cj.symm))
  have r2 := a.forced ij ef ir jr (Or.inl ci.symm)
  have z2 := a.forced ij ef (Ne.symm hn.1) jz (Or.inl cz)
  have ze := Remainder.split (b:=w s) r2 z2 ci.symm cj.symm cz
  exact a.sep _ _ _ rs (Ne.symm hn.2) sz ze (by simp [det,eg])

theorem no_light (sz : Fintype.card F = 3) (c : C) :
    3 ≤ (fiber (tint w) c).card := by
  let S := (univ : Finset I) \ fiber (tint w) c
  by_contra! low
  have n := a.size
  have big : 10 < S.card := by unfold S; rw [card_sdiff (subset_univ _),card_univ];omega
  have inj : Set.InjOn v S := by
    intro i hi j hj eq
    by_contra ij
    have ne := a.cross ij eq
    have h1 := a.crossing ij eq
    have ic : tint w i ≠ c := fun e => (mem_sdiff.mp hi).2 (mem_fiber.mpr e)
    have jc : tint w j ≠ c := fun e => (mem_sdiff.mp hj).2 (mem_fiber.mpr e)
    have u := a.color_pair ic
    have g := a.color_pair jc
    have h : (fiber (tint w) c).card ≤ 1 ∨ (fiber (tint w) c).card = 2 := by omega
    rcases h with h|h
    · omega
    let T := ({tint w i,tint w j,c} : Finset C)
    have tc : T.card = 3 := by simp [T,ne,ic,jc]
    have d := sum_le_sum (s:=univ \ T) (fun x _ => a.color_bound x)
    rw [sum_const,card_sdiff (subset_univ _),card_univ,shade_size,tc,smul_eq_mul] at d
    have e := sum_sdiff (subset_univ T) (f:=fun x => (fiber (tint w) x).card)
    rw [total] at e
    have s : ∑ x ∈ T, (fiber (tint w) x).card =
        (fiber (tint w) (tint w i)).card+(fiber (tint w) (tint w j)).card+
        (fiber (tint w) c).card := by
      simp [T,ic,jc,ne,add_assoc]
    rw [s] at e
    dsimp only at e
    omega
  have m := card_le_univ (S.image v)
  rw [card_image_of_injOn inj,Fintype.card_prod,sz] at m
  omega

theorem three (sz : Fintype.card F = 3) : False := by
  have n := a.size
  obtain ⟨c,hc⟩ := Classical.byContradiction
    (p:=∃ c,4 ≤ (fiber (tint w) c).card) (by
      intro h
      push_neg at h
      have z := uniform (tint w) (t:=3) (fun x => Nat.le_of_lt_succ (h x))
      rw [shade_size] at z
      omega)
  let code := fun t : I × I => (tint w t.1,tint w t.2)
  have sub : (reps v).image code ⊆ codes c := by
    intro y hy
    obtain ⟨⟨i,j⟩,e,rfl⟩ := mem_image.mp hy
    obtain ⟨ij,eq⟩ := rep_mem e
    have h := a.crossing ij eq
    have u := a.no_light sz (tint w i)
    have t := a.no_light sz (tint w j)
    change (fiber (tint w) (tint w i)).card+(fiber (tint w) (tint w j)).card ≤ _ at h
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,a.cross ij eq⟩
    · intro e1
      change tint w i = c at e1
      rw [e1] at h
      omega
    · intro e1
      change tint w j = c at e1
      rw [e1] at h
      omega
  have inj : Set.InjOn code (reps v) := by
    rintro ⟨i,j⟩ u ⟨r,s⟩ t eq
    obtain ⟨ij,he⟩ := rep_mem u
    obtain ⟨rs,hf⟩ := rep_mem t
    obtain ⟨x,y⟩ := Prod.mk.inj eq
    have ir := a.no_second ij he rs hf x y (a.no_light sz _)
    exact Prod.ext ir (a.same_ink y (he.symm.trans ((congrArg v ir).trans hf)))
  have h := card_le_card sub
  rw [card_image_of_injOn inj,codes_size] at h
  have b := lower v
  rw [Fintype.card_prod,sz] at b
  omega
end Mixed

theorem twelve : Limit 12 12 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply reduce_to
  intro J _ P h n
  exact (mixed_of (q:=3) (by decide) (by decide) P h n).three (ZMod.card _)
end Remainder

end LatticeAreas
