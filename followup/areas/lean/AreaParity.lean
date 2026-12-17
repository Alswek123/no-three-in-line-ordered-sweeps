import AreaDivide
import AreaBinary

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

namespace Remainder
abbrev R := ZMod 4 × ZMod 4
abbrev C := ZMod 2 × ZMod 2
def shade (x : R) : C := ((x.1.val : ZMod 2),(x.2.val : ZMod 2))

set_option maxHeartbeats 26000000
set_option maxRecDepth 80000

theorem shade_sub : ∀ a b : R, shade (b-a) = shade b - shade a := by decide +kernel

theorem together : ∀ a b c : R, shade a = shade b → shade a = shade c →
    det a b c = 0 := by decide +kernel

theorem forbid : ∀ a b : R, shade a = shade b →
    ∃ v : C, v ≠ shade a ∧ ∀ c : R, shade c = v → det a b c = 0 := by decide +kernel

theorem offset : ∀ a b c : R, shade c = shade a ∨ shade c = shade b →
    det a b c ≠ 0 → det a b c = 2 := by decide +kernel

theorem line_det : ∀ u : R, shade u ≠ 0 → ∀ a : R, det 0 u a = 2 →
    ∀ b : R, det 0 u b = 2 → ∀ c : R, det 0 u c = 2 →
    det a b c = 0 := by decide +kernel

theorem translate (a b c : R) : det 0 (b-a) (c-a) = det a b c := by simp [det]

theorem same_offset {x y a b c : R} (ne : shade x ≠ shade y) (u : det x y a = 2)
    (v : det x y b = 2) (w : det x y c = 2) : det a b c = 0 := by
  have h : shade (y-x) ≠ 0 := by rw [shade_sub];exact sub_ne_zero.mpr ne.symm
  have eq := line_det _ h (a-x) ((translate _ _ _).trans u)
    (b-x) ((translate _ _ _).trans v) (c-x) ((translate _ _ _).trans w)
  simpa [det] using eq

theorem split {x y a b c : R} (u : det x y a = 2) (w : det x y c = 2)
    (ha : shade a = shade x) (hb : shade b = shade y) (hc : shade c = shade x) :
    det a b c = 0 := by
  have e : det (0:R) (b-a-(y-x)) (c-a) = 0 := by
    apply together
    · rw [shade_sub,shade_sub,shade_sub,ha,hb,sub_self];rfl
    rw [shade_sub,hc,ha,sub_self];rfl
  simp only [det,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,sub_zero] at e u w ⊢
  linear_combination e + w - u

theorem shade_size : Fintype.card C = 4 := by rw [Fintype.card_prod,ZMod.card]
theorem R_size : Fintype.card R = 16 := by rw [Fintype.card_prod,ZMod.card]

theorem four_safe {w : I → R} [Fintype I] (h : Safe w) : Fintype.card I ≤ 6 := by
  let f := shade ∘ w
  have few (c : C) : (fiber f c).card ≤ 2 := by
    by_contra! u
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp u
    exact h _ _ _ ij ik jk (together _ _ _ ((mem_fiber.mp hi).trans (mem_fiber.mp hj).symm)
      ((mem_fiber.mp hi).trans (mem_fiber.mp hk).symm))
  by_cases inj : Function.Injective f
  · have t := Fintype.card_le_of_injective _ inj
    rw [shade_size] at t
    omega
  rw [Function.Injective] at inj
  push_neg at inj
  obtain ⟨i,j,e,ij⟩ := inj
  obtain ⟨c,hc,he⟩ := forbid _ _ e
  have miss : fiber f c = ∅ := by
    apply eq_bot_iff.mpr
    intro k hk
    exfalso
    have ek : f k = c := mem_fiber.mp hk
    have ki : k ≠ i := by intro h1;apply hc;exact ek.symm.trans (congrArg f h1)
    have kj : k ≠ j := by intro h1;apply hc;exact ek.symm.trans ((congrArg f h1).trans e.symm)
    exact h _ _ _ ij ki.symm kj.symm (he _ ek)
  have t := sum_le_sum (s:=univ.erase c) (fun x _ => few x)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,shade_size,smul_eq_mul] at t
  have r := sum_erase_add (s:=univ) (fun x => (fiber f x).card) (mem_univ c)
  rw [total] at r
  dsimp only at r
  rw [miss,card_empty,add_zero] at r
  rw [← r]
  exact t

theorem four_bound : Limit 4 6 := by
  intro I _ P a
  exact four_safe (w:=red 4 P)
    (fun i j k ij ik jk e => a i j k ij ik jk ((vanishes 4 P i j k).mp e))
end Remainder

end LatticeAreas
