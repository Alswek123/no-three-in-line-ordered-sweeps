import FareyCode
import FareyPairs
import Mathlib.Order.Interval.Finset.Nat

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Counting pairs of shapes and directions in a fixed dyadic block.
The same count will serve intersections and disjoint pairs. -/

def gap (c e : Code) := apart c.v e.v * apart c.u e.u

def blocks (n H K R S A B : ℕ) : Finset (Code × Code) :=
  let g := (couples H K A) ×ˢ (couples R S B)
  let h := Ico 1 (n/(H*R)+1) ×ˢ Ico 1 (n/(K*S)+1)
  (g ×ˢ h).image fun p =>
    (⟨p.1.1.1,p.1.2.1,p.2.1⟩,⟨p.1.1.2,p.1.2.2,p.2.2⟩)

private theorem scales (n H R : ℕ) :
    (Ico 1 (n/(H*R)+1)).card = n/(H*R) := by simp

theorem block_count {n H K R S A B : ℕ}
    (hH : 0 < H) (hK : 0 < K) (hR : 0 < R) (hS : 0 < S) :
    (blocks n H K R S A B).card ≤ 25600*(A*B)*n^2 := by
  unfold blocks
  refine card_image_le.trans ?_
  simp only [card_product,scales]
  calc
    _ ≤ (160*A*H*K)*(160*B*R*S)*(n/(H*R)*(n/(K*S))) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (couples_bound hH hK) (couples_bound hR hS))
    _ = 25600*(A*B)*((n/(H*R)*(H*R))*(n/(K*S)*(K*S))) := by ring
    _ ≤ _ := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.div_mul_le_self _ _)
        (Nat.div_mul_le_self _ _))

theorem block_mem {c e : Code} {n H K R S A B : ℕ}
    (gc : Good n c) (ge : Good n e) (hH : 0 < H) (hK : 0 < K) (hR : 0 < R) (hS : 0 < S)
    (v : H ≤ height c.v ∧ height c.v < 2*H)
    (w : K ≤ height e.v ∧ height e.v < 2*K)
    (r : R ≤ height c.u ∧ height c.u < 2*R)
    (s : S ≤ height e.u ∧ height e.u < 2*S)
    (a : apart c.v e.v ≤ A) (b : apart c.u e.u ≤ B) :
    (c,e) ∈ blocks n H K R S A B := by
  have q : c.k ≤ n/(H*R) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hH hR)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul v.1 r.1)).trans gc.2.2.2.2.2
  have z : e.k ≤ n/(K*S) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hK hS)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul w.1 s.1)).trans ge.2.2.2.2.2
  unfold blocks
  refine mem_image.mpr ⟨(((c.v,e.v),(c.u,e.u)),(c.k,e.k)),?_,rfl⟩
  simp only [mem_product,mem_Ico]
  exact ⟨⟨couples_mem gc.1 ge.1 v.1 v.2 w.1 w.2 a,
    couples_mem gc.2.1 ge.2.1 r.1 r.2 s.1 s.2 b⟩,
    ⟨gc.2.2.2.2.1,Nat.lt_succ_of_le q⟩,ge.2.2.2.2.1,Nat.lt_succ_of_le z⟩

end Separation
