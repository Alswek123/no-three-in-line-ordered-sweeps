import NoFillRadial

namespace NoFill
open Prellberg.Conic Finset
noncomputable section
open scoped Classical

variable {z t : ℝ} {m : ℕ} {T : Finset Point} {w : Point → ℝ}

structure Full (z : ℝ) (m : ℕ) (t : ℝ) (T : Finset Point) (w : Point → ℝ) : Prop where
  side : 1 ≤ m
  hz : Rate z
  pack : Packing m T w
  total : ∑ p ∈ T, w p=2*(m:ℝ)
  sites : ∀ p ∈ T, Site z m t p
  x : ∀ p ∈ T, p.1 ∈ block 0 m
  y : ∀ p ∈ T, p.2 ∈ block 0 m

theorem Full.by_x (h : Full z m t T w) (f : ℝ → ℝ) :
    ∑ p ∈ T, w p*f (rad m p.1) = 2*∑ i ∈ block 0 m, f (rad m i) :=
  levels_full _ h.pack.col h.x (by rw [block_card,h.total]) (fun i => f (rad m i))

theorem Full.by_both (h : Full z m t T w) (f : ℝ → ℝ) :
    ∑ p ∈ T, w p*(f (rad m p.1)+f (rad m p.2)) =
      4*∑ i ∈ block 0 m, f (rad m i) := by
  have e : ∑ p ∈ T, w p*f (rad m p.2) = 2*∑ i ∈ block 0 m, f (rad m i) :=
    levels_full _ h.pack.row h.y (by rw [block_card,h.total]) (fun i => f (rad m i))
  simp only [mul_add,sum_add_distrib,h.by_x f,e]
  ring

theorem low_pos (h : Rate z) (a : 1 ≤ m) : 0 < low z m := by
  unfold low
  have mp : 0 < (m:ℝ) := by positivity
  linarith only [mp,mul_lt_mul_of_pos_right h.small mp]

theorem gap_pos (h : Rate z) (a : 1 ≤ m) : low z m < high z m := by
  unfold low high
  linarith only [mul_pos h.pos (show (0:ℝ)<m by positivity)]

def sign (z : ℝ) (m : ℕ) (x : ℝ) : ℤ :=
  if x < low z m then 1 else if high z m < x then -1 else 0

theorem sign_sum (h : Full z m t T w) :
    ∑ i ∈ block 0 m, sign z m (rad m i) = 0 := by
  let f := fun x : ℝ => (sign z m x:ℝ)
  have l := gap_pos h.hz h.side
  have pa (x : ℝ) (a : mid z m x) : f x=0 := by
    simp [f,sign,not_lt.mpr a.1,not_lt.mpr a.2]
  have e : ∑ p ∈ T, w p*(f (rad m p.1)+f (rad m p.2))=0 := by
    apply sum_eq_zero
    intro p hp
    rcases h.sites p hp with ⟨x,y,_⟩|⟨x,_⟩
    · rw [pa _ x,pa _ y,add_zero,mul_zero]
    rcases x with ⟨x,y⟩|⟨x,y⟩
    · simp [f,sign,x,y,not_lt.mpr (l.trans y).le]
    simp [f,sign,x,y,not_lt.mpr (l.trans x).le]
  rw [h.by_both] at e
  have a : (∑ i ∈ block 0 m, (sign z m (rad m i):ℝ))=0 := by linarith only [e]
  exact_mod_cast a

theorem odd_impossible {b : ℕ} (h : Full z (2*b+1) t T w) : False := by
  have e := sign_sum h
  rw [radial_odd] at e
  have c : sign z (2*b+1) 0=1 := if_pos (low_pos h.hz h.side)
  rw [c] at e
  omega

end
end NoFill
