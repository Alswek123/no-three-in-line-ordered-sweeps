import FareyFinal

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! The direction and the reduced parameter vector play symmetric roles.
A sufficiently tall primitive vector cannot be parallel to the corresponding
vector of any other triple in the separated board. -/

theorem positive_vec {v : Vec} (h : primitive v) : 0 < height v := by
  obtain ⟨a,b,e⟩ := h
  by_contra! he
  unfold height at he
  have x : v.1 = 0 := by omega
  have y : v.2 = 0 := by omega
  simp [x,y] at e

theorem ray_height {v w : Vec} (pv : primitive v) (pw : primitive w)
    (d : det v w = 0) : height v ≤ height w := by
  obtain ⟨t,rfl⟩ := on_ray pv d
  have ht := positive_vec pw
  rw [times_height] at ht ⊢
  have z : t.natAbs ≠ 0 := fun hz => by rw [hz,zero_mul] at ht; omega
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero z)

theorem same_height {v w : Vec} (pv : primitive v) (pw : primitive w)
    (d : det v w = 0) : height v = height w := by
  refine le_antisymm (ray_height pv pw d) (ray_height pw pv ?_)
  unfold det at d ⊢
  linear_combination -d

theorem apart_bound {v w : Vec} (a : 0 < height v) (b : 0 < height w) :
    apart v w ≤ 3*(height v * height w) := by
  have m := Nat.mul_pos a b
  have x : (v.1*w.2).natAbs ≤ height v * height w := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  have y : (v.2*w.1).natAbs ≤ height v * height w := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _)
  unfold apart det
  omega

theorem Good.product {c : Code} {n : ℕ} (a : Good n c) :
    height c.v * height c.u ≤ n :=
  (Nat.le_mul_of_pos_left _ a.2.2.2.2.1).trans a.2.2.2.2.2

theorem gap_estimates {n T : ℕ} {c e : Code} (a : Good n c) (b : Good n e)
    (h : T < gap c e) :
    (T+1)*(height c.v*height e.v) ≤ apart c.v e.v * (3*n^2) ∧
    (T+1)*(height c.u*height e.u) ≤ apart c.u e.u * (3*n^2) := by
  have hu := apart_bound a.2.2.2.1 b.2.2.2.1
  have hv := apart_bound a.2.2.1 b.2.2.1
  constructor
  · calc
      _ ≤ apart c.v e.v * (3*(height c.u * height e.u)) * (height c.v * height e.v) :=
        Nat.mul_le_mul_right _ ((show T+1 ≤ gap c e from h).trans (Nat.mul_le_mul_left _ hu))
      _ = apart c.v e.v * (3*((height c.v * height c.u)*(height e.v * height e.u))) := by ring
      _ ≤ _ := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul a.product b.product))
  · calc
      _ ≤ (3*(height c.v * height e.v))*apart c.u e.u * (height c.u * height e.u) :=
        Nat.mul_le_mul_right _ ((show T+1 ≤ gap c e from h).trans (Nat.mul_le_mul_right _ hv))
      _ = apart c.u e.u * (3*((height c.v * height c.u)*(height e.v * height e.u))) := by ring
      _ ≤ _ := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul a.product b.product))

def Large (n T : ℕ) (v : Vec) := 3*n^2 < (T+1)*(height v)^2

theorem large_unique {n T : ℕ} {c e : Code} (a : Good n c) (b : Good n e)
    (h : T < gap c e) :
    (Large n T c.v → det c.v e.v ≠ 0) ∧ (Large n T c.u → det c.u e.u ≠ 0) := by
  obtain ⟨v,u⟩ := gap_estimates a b h
  constructor
  · intro l d
    have q := same_height a.1 b.1 d
    rw [← q,← sq,apart,d,Int.natAbs_zero,zero_add,one_mul] at v
    exact not_le_of_gt l v
  · intro l d
    have q := same_height a.2.1 b.2.1 d
    rw [← q,← sq,apart,d,Int.natAbs_zero,zero_add,one_mul] at u
    exact not_le_of_gt l u

end Separation
