import FareyBlock
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Five logarithmic choices. The first four classify the two directions
and the two shapes. The fifth classifies the directional determinant. -/

abbrev Indices := ℕ × ℕ × ℕ × ℕ × ℕ

def menu (L : ℕ) : Finset Indices :=
  range L ×ˢ range L ×ˢ range L ×ˢ range L ×ˢ range L

def piece (n T : ℕ) (p : Indices) :=
  blocks n (2^p.1) (2^p.2.1) (2^p.2.2.1) (2^p.2.2.2.1)
     (2*2^p.2.2.2.2) (T/2^p.2.2.2.2)

def pool (n L T : ℕ) := (menu L).biUnion (piece n T)

theorem menu_size (L : ℕ) : (menu L).card = L^5 := by
  simp only [menu,card_product,card_range]
  ring

theorem piece_bound (n T : ℕ) (p : Indices) :
    (piece n T p).card ≤ 51200*T*n^2 := by
  unfold piece
  refine (block_count (by positivity) (by positivity) (by positivity) (by positivity)).trans ?_
  have a := Nat.div_mul_le_self T (2^p.2.2.2.2)
  calc
    _ = 51200*(T/2^p.2.2.2.2 * 2^p.2.2.2.2)*n^2 := by ring
    _ ≤ 51200*T*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)

theorem pool_bound (n L T : ℕ) :
    (pool n L T).card ≤ 51200*T*L^5*n^2 := by
  refine (card_biUnion_le_card_mul (menu L) (piece n T)
      (51200*T*n^2) (fun p _ => piece_bound n T p)).trans ?_
  rw [menu_size]
  exact le_of_eq (by ring)

theorem Good.heights {n : ℕ} {c : Code} (gc : Good n c) :
    height c.v ≤ n ∧ height c.u ≤ n := by
  have a : height c.v * height c.u ≤ n :=
    (Nat.le_mul_of_pos_left _ gc.2.2.2.2.1).trans gc.2.2.2.2.2
  exact ⟨(Nat.le_mul_of_pos_right _ gc.2.2.2.1).trans a,
         (Nat.le_mul_of_pos_left _ gc.2.2.1).trans a⟩

theorem bin {a L : ℕ} (ha : 0 < a) (hb : a < 2^L) :
    ∃ i ∈ range L, 2^i ≤ a ∧ a < 2*2^i := by
  refine ⟨Nat.log 2 a,mem_range.mpr (Nat.log_lt_of_lt_pow ha.ne' hb),
     Nat.pow_log_le_self _ ha.ne',?_⟩
  simpa only [pow_succ',Nat.succ_eq_add_one] using
    Nat.lt_pow_succ_log_self (show 1 < 2 by decide) a

theorem pool_mem {n L T : ℕ} (hn : n < 2^L) (hT : T < 2^L)
    {c e : Code} (gc : Good n c) (ge : Good n e) (h : gap c e ≤ T) :
    (c,e) ∈ pool n L T := by
  obtain ⟨i,hi,vi⟩ := bin gc.2.2.1 (lt_of_le_of_lt gc.heights.1 hn)
  obtain ⟨j,hj,vj⟩ := bin ge.2.2.1 (lt_of_le_of_lt ge.heights.1 hn)
  obtain ⟨r,hr,vr⟩ := bin gc.2.2.2.1 (lt_of_le_of_lt gc.heights.2 hn)
  obtain ⟨s,hs,vs⟩ := bin ge.2.2.2.1 (lt_of_le_of_lt ge.heights.2 hn)
  unfold gap at h
  have a : apart c.v e.v ≤ T := (Nat.le_mul_of_pos_right _
    (show 0 < apart c.u e.u from Nat.succ_pos _)).trans h
  obtain ⟨k,hk,u,f⟩ := bin (show 0 < apart c.v e.v from Nat.succ_pos _) (lt_of_le_of_lt a hT)
  refine mem_biUnion.mpr ⟨(i,j,r,s,k),?_,?_⟩
  · simp only [menu,mem_product]
    exact ⟨hi,hj,hr,hs,hk⟩
  change (c,e) ∈ blocks n (2^i) (2^j) (2^r) (2^s) (2*2^k) (T/2^k)
  apply block_mem gc ge (by positivity) (by positivity) (by positivity) (by positivity)
    vi vj vr vs f.le
  rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
  exact (Nat.mul_le_mul_right _ u).trans h

end Separation
