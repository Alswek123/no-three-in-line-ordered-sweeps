import FareyGrid

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Quantitative separation without the additive ones, for nonzero
determinants. On incident triples both determinants are necessarily nonzero
under the indicated lower bounds on both heights of one triple. -/

def volume (c e : Code) :=
  (height c.v * height e.v) * (height c.u * height e.u)

def sep (c e : Code) := (det c.v e.v).natAbs * (det c.u e.u).natAbs

theorem volume_le {n : ℕ} {c e : Code} (g : Good n c) (f : Good n e) :
    volume c e ≤ n^2 := by
  have a := Nat.mul_le_mul g.product f.product
  unfold volume
  exact (le_of_eq (by ring :
    height c.v*height e.v*(height c.u*height e.u) =
    height c.v*height c.u*(height e.v*height e.u))).trans (a.trans_eq (by ring))

theorem gap_le {c e : Code} (a : det c.v e.v ≠ 0) (b : det c.u e.u ≠ 0) :
    gap c e ≤ 4 * sep c e := by
  have h (z : ℤ) (he : z ≠ 0) : z.natAbs + 1 ≤ 2*z.natAbs := by omega
  exact (Nat.mul_le_mul (h _ a) (h _ b)).trans_eq (by unfold sep; ring)

theorem global_gap {n L : ℕ} {c e : Code} (hn : 0 < n) (hl : 0 < L)
    (g : Good n c) (f : Good n e) (r : n/L^6 < gap c e)
    (a : det c.v e.v ≠ 0) (b : det c.u e.u ≠ 0) :
    volume c e < 4*n*L^6*sep c e := by
  have h : n < 4 * sep c e * L^6 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (r.trans_le (gap_le a b))
  refine lt_of_le_of_lt (volume_le g f) ?_
  exact lt_of_eq_of_lt (by ring : n^2 = n*n)
    ((Nat.mul_lt_mul_of_pos_left h hn).trans_eq (by ring))

theorem incident_gap {n L : ℕ} {c e : Code} (hl : 0 < L)
    (g : Good n c) (f : Good n e) (r : n^2/L^6 < gap c e)
    (a : det c.v e.v ≠ 0) (b : det c.u e.u ≠ 0) :
    volume c e < 4*L^6*sep c e := by
  have h : n^2 < 4 * sep c e * L^6 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (r.trans_le (gap_le a b))
  exact lt_of_le_of_lt (volume_le g f) (h.trans_eq (by ring))

def HighEnough (L : ℕ) (c : Code) : Prop :=
  2*L^3 ≤ height c.v ∧ 2*L^3 ≤ height c.u

theorem incident_labels {n L : ℕ} {c e : Code} (hn : 0 < n) (hl : 0 < L)
    (g : Good n c) (f : Good n e) (r : n^2/L^6 < gap c e)
    (a : HighEnough L c) :
    det c.v e.v ≠ 0 ∧ det c.u e.u ≠ 0 ∧ volume c e < 4*L^6*sep c e := by
  have h (v : Vec) (hh : 2*L^3 ≤ height v) : Large n (n^2/L^6) v := by
    have w : n^2 < (n^2/L^6+1)*L^6 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    calc
      3*n^2 < 4*n^2 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ < 4*((n^2/L^6+1)*L^6) := Nat.mul_lt_mul_of_pos_left w (by decide)
      _ = (n^2/L^6+1)*(2*L^3)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
  have u := large_unique g f r
  have m := u.1 (h _ a.1)
  have k := u.2 (h _ a.2)
  exact ⟨m,k,incident_gap hl g f r m k⟩

end Separation
