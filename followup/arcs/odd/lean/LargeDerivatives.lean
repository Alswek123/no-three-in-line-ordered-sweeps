import LargeSwitch

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p q : Bi K} {z : K × K} {n : ℕ}

def partX (p : Bi K) := switch K (derivative (switch K p))
abbrev partY (p : Bi K) := derivative p

theorem partX_mul (p q : Bi K) :
    partX (p*q) = partX p*q+p*partX q := by
  simp only [partX,map_mul,derivative_mul,map_add,switch_inv]

theorem partX_add (p q : Bi K) : partX (p+q) = partX p+partX q := by
  simp only [partX,map_add]

theorem partX_sub (p q : Bi K) : partX (p-q) = partX p-partX q := by
  simp only [partX,map_sub]

theorem partX_cc (a : K) : partX (cc a) = 0 := by
  rw [partX,switch_cc,cc,derivative_C,map_zero]

theorem partX_x : partX (xx K) = 1 := by
  rw [partX,switch_x,yy,derivative_X,map_one]

theorem partX_y : partX (yy K) = 0 := by
  rw [partX,switch_y,xx,derivative_C,map_zero]

theorem pY_coeff (p : Bi K) (i j : ℕ) :
    ((partY p).coeff i).coeff j = (p.coeff (i+1)).coeff j * ↑(i+1:ℕ) := by
  rw [partY,coeff_derivative,← Nat.cast_succ,coeff_mul_natCast]

theorem pX_coeff (p : Bi K) (i j : ℕ) :
    ((partX p).coeff i).coeff j = (p.coeff i).coeff (j+1) * ↑(j+1:ℕ) := by
  rw [partX,switch_coeff]
  rw [show derivative (switch K p) = partY (switch K p) from rfl,pY_coeff,switch_coeff]

theorem pY_deg (p : Bi K) : td (partY p) ≤ td p-1 := by
  rw [td_le]
  intro i j h
  rw [pY_coeff,td_le.mp (show td p ≤ td p from le_rfl) _ _ (by omega),zero_mul]

theorem pX_deg (p : Bi K) : td (partX p) ≤ td p-1 := by
  unfold partX
  rw [switch_deg]
  simpa only [switch_deg] using pY_deg (switch K p)

theorem grad_order [Infinite K] (h : Thick z (n+1) p) :
    Thick z n (partX p) ∧ Thick z n (partY p) := by
  induction n generalizing p with
  | zero => exact ⟨thick_all _ _,thick_all _ _⟩
  | succ n ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := h.pieces
    have h1 : partX (DX z) = 1 := by
      rw [show DX z = xx K - cc z.1 from map_sub C _ _,partX_sub,partX_x,partX_cc,sub_zero]
    have h2 : partX (DY z) = 0 := by
      rw [show DY z = yy K - cc z.2 from rfl,partX_sub,partX_y,partX_cc,sub_zero]
    have dx := thick_DX z
    have dy := thick_DY z
    constructor
    · rw [partX_add,partX_mul,partX_mul,h1,h2,one_mul,zero_mul,zero_add]
      exact ((hu.add
        ((dx.mul (ih hu).1).weaken (by omega))).add ((dy.mul (ih hv).1).weaken (by omega)))
    have h3 : derivative (DX z) = 0 := derivative_C
    have h4 : derivative (DY z) = 1 := by simp [DY]
    rw [partY,map_add,derivative_mul,derivative_mul,h3,h4,one_mul,zero_mul,zero_add]
    exact ((dx.mul (ih hu).2).weaken (by omega)).add (hv.add
      ((dy.mul (ih hv).2).weaken (by omega)))

end Larger

end OddSecants
