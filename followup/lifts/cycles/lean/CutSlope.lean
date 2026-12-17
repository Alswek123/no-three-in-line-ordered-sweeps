import CutPoints
import Mathlib.Tactic.LinearCombination

namespace CutBoard

set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

theorem cross (a b c : Point) (hab : code a < code b) (hac : code a < code c)
    (ha : a.2 ≤ 485) (h : Aligned a b c) :
    rise a b * gap a c = rise a c * gap a b := by
  have ib (d : Point) (hd : code a < code d) :
      (gap a d : ℤ) = (500 * (d.1 : ℤ) + d.2) - (500 * (a.1 : ℤ) + a.2) := by
    unfold gap
    rw [Int.ofNat_sub hd.le]
    unfold code
    push_cast
    rfl
  have ir (d : Point) (hd : code a < code d) :
      (rise a d : ℤ) = (d.2 : ℤ) + 485 * gap a d - a.2 := by
    have hi : 0 < gap a d := Nat.sub_pos_of_lt hd
    have hge : a.2 ≤ d.2 + 485 * gap a d := by omega
    unfold rise
    rw [Int.ofNat_sub hge]
    push_cast
    rfl
  unfold Aligned det at h
  have hs := congrArg (fun k : ℕ => (k : ℤ)) h
  dsimp only at hs
  push_cast at hs
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_mul, Int.ofNat_mul, ir b hab, ir c hac, ib b hab, ib c hac]
  linear_combination -500 * hs

theorem collide (a b c : Point) (m : ℕ) (hab : code a < code b)
    (hac : code a < code c) (ha : a.2 ≤ 485) (h : Aligned a b c) :
    key a m b = key a m c := by
  have hb : 0 < gap a b := Nat.sub_pos_of_lt hab
  have hc : 0 < gap a c := Nat.sub_pos_of_lt hac
  have e : rise a b * 1099511627776 * gap a c = rise a c * 1099511627776 * gap a b := by
    rw [mul_right_comm, cross _ _ _ hab hac ha h, mul_right_comm]
  unfold key
  rw [← Nat.mul_div_mul_right (rise a b * 1099511627776) (gap a b) hc,
      ← Nat.mul_div_mul_right (rise a c * 1099511627776) (gap a c) hb, e, mul_comm (gap a b)]

theorem registered {f : Point → ℕ} {l : List Point} {x : Point} (hx : x ∈ l) :
    (bits f l).testBit (f x) = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [bits, Nat.testBit_or]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [Nat.testBit_two_pow_self]
    · simp [ih hx]

theorem separate {f : Point → ℕ} {l : List Point} (h : clear f l = true)
    {b c : Point} (hb : b ∈ l) (hc : c ∈ l) (hn : b ≠ c) : f b ≠ f c := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    rw [clear, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ha {d : Point} (hd : d ∈ l) : f a ≠ f d := by
      intro eq
      have h' := h.1
      rw [eq, registered hd] at h'
      contradiction
    rcases List.mem_cons.mp hb with rfl|hb'
    · exact ha (List.mem_of_ne_of_mem (Ne.symm hn) hc)
    rcases List.mem_cons.mp hc with rfl|hc'
    · exact Ne.symm (ha hb')
    exact ih h.2 hb' hc'

theorem cyclic {a b c : Point} (h : Aligned a b c) : Aligned b c a := by
  unfold Aligned det at *
  omega

theorem check_legal (l : List Point) (ms : List ℕ) (h : guardSlope l ms = true) :
    Legal l.toFinset := by
  induction l generalizing ms with
  | nil =>
    intro a ha
    simp at ha
  | cons a l ih =>
    cases ms with
    | nil => simp [guardSlope] at h
    | cons m ms =>
      simp only [guardSlope, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      have tail := ih ms h.2
      have main {b c : Point} (hb : b ∈ l) (hc : c ∈ l) (hn : b ≠ c) :
          ¬Aligned a b c := by
        intro hh
        exact separate h.1.2 hb hc hn
          (collide a b c m (h.1.1.2 _ hb) (h.1.1.2 _ hc) h.1.1.1 hh)
      intro x hx y hy z hz hxy hxz hyz hbad
      simp only [List.mem_toFinset,List.mem_cons] at hx hy hz
      rcases hx with rfl | hx'
      · exact main (hy.resolve_left (Ne.symm hxy)) (hz.resolve_left (Ne.symm hxz)) hyz hbad
      rcases hy with rfl | hy'
      · exact main (hz.resolve_left (Ne.symm hyz)) hx' (Ne.symm hxz) (cyclic hbad)
      rcases hz with rfl | hz'
      · exact main hx' hy' hxy (cyclic (cyclic hbad))
      exact tail _ (List.mem_toFinset.mpr hx') _ (List.mem_toFinset.mpr hy')
        _ (List.mem_toFinset.mpr hz') hxy hxz hyz hbad

theorem witness_legal : Legal witness.toFinset :=
  check_legal witness moduli check_witness

end CutBoard
