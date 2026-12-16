import NoFillFull

namespace NoFill
open Finset
noncomputable section

variable {z : ℝ} {a b k e : ℕ}

structure Cut (z : ℝ) (b a k : ℕ) : Prop where
  inner : 1 ≤ a
  total : b=k+2*a
  lo : (a:ℝ)-1/2 < low z (2*b)
  hi : low z (2*b) < (a:ℝ)+1/2

theorem exists_cut (hz : Rate z) (hb : 2 ≤ b) : ∃ a k, Cut z b a k := by
  let a := ⌊low z (2*b)+1/2⌋₊
  have br : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have bp : 0 < (b:ℝ) := by positivity
  have lo : 1/2 < low z (2*b) := by
    unfold low
    push_cast
    linarith only [br,mul_lt_mul_of_pos_right hz.small bp]
  have hi : low z (2*b) < (b:ℝ)/2 := by
    unfold low
    push_cast
    linarith only [mul_pos hz.pos bp]
  have s : (a:ℝ) ≤ low z (2*b)+1/2 := Nat.floor_le (by linarith only [lo])
  have p : low z (2*b)+1/2 < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have q : 1 ≤ a := by
    by_contra! h
    rw [show a=0 by omega,Nat.cast_zero] at p
    linarith only [p,lo]
  have t : 2*a < b+1 := by
    exact_mod_cast (show 2*(a:ℝ) < (b:ℝ)+1 by linarith only [s,hi])
  refine ⟨a,b-2*a,q,by omega,?_,by linarith only [p]⟩
  apply lt_of_le_of_ne (by linarith only [s])
  intro h
  apply never_int hz (m:=2*b) (by omega) ((b:ℤ)-2*a+1)
  unfold low at h
  push_cast at h ⊢
  linarith only [h]

structure Center (z : ℝ) (b e : ℕ) : Prop where
  odd : e%2=1
  lower : (e:ℝ)-1 < z*b
  levels : ∃ l : ℤ, central z (2*b)=block l e ∧ midpoint l e=(b:ℝ)

theorem exists_center (hz : Rate z) (hb : 1 ≤ b) : ∃ e, Center z b e := by
  let r := ⌊z*b/2⌋₊
  have p : 0 < z := hz.pos
  have a : (r:ℝ) ≤ z*b/2 := Nat.floor_le (by positivity)
  have d : z*b/2 < (r:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨2*r+1,by omega,?_,(b:ℤ)-r,?_,?_⟩
  · push_cast
    apply lt_of_le_of_ne (by linarith only [a])
    intro h
    apply never_nat hz b hb (2*r)
    push_cast
    linarith only [h]
  · ext i
    rw [central,in_band,in_block]
    push_cast
    constructor
    · rintro ⟨l,u⟩
      have t : (b:ℤ)-r < i+1 := by
        exact_mod_cast (show (b:ℝ)-r < (i:ℝ)+1 by linarith only [l,d])
      have s : i < (b:ℤ)+r+1 := by
        exact_mod_cast (show (i:ℝ)<(b:ℝ)+r+1 by linarith only [u,d])
      omega
    rintro ⟨l,u⟩
    have t : (b:ℝ)-r ≤ (i:ℝ) := by exact_mod_cast l
    have s : (i:ℝ) ≤ (b:ℝ)+r := by exact_mod_cast (show i ≤ (b:ℤ)+r by omega)
    constructor <;> linarith only [t,s,a]
  unfold midpoint
  push_cast
  ring

theorem Center.card (h : Center z b e) : (central z (2*b)).card=e := by
  obtain ⟨l,eq,_⟩ := h.levels
  rw [eq,block_card]

theorem Center.sum (h : Center z b e) : ∑ j ∈ central z (2*b), (j:ℝ) = (b:ℝ)*e := by
  obtain ⟨l,eq,mid⟩ := h.levels
  rw [eq,mul_comm]
  simpa only [add_zero,mid] using block_lin l e 0

theorem Center.sq (h : Center z b e) :
    ∑ j ∈ central z (2*b), (j:ℝ)^2 = e*((b:ℝ)^2+((e:ℝ)^2-1)/12) := by
  obtain ⟨l,eq,mid⟩ := h.levels
  rw [eq]
  simpa only [add_zero,mid] using block_sq l e 0

end
end NoFill
