import RowDef

namespace RowPacking

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
open Finset

theorem block_loss {p q z : ℕ} (hp : p ≤ 2) (hq : q ≤ 2)
    (hz : z + p*q ≤ 4) : p+q+z+(2-max p q) ≤ 6 := by
  have hs : p+q = max p q + min p q := by omega
  have h : min p q ≤ p*q := by
    by_cases hu : p=0
    · simp [hu]
    have h1 : 1 ≤ p := by omega
    exact le_trans (min_le_right _ _) (by simpa only [one_mul] using Nat.mul_le_mul_right q h1)
  omega

theorem path_loss {x y a b z : ℕ}
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 3)
    (h : x+2*a+2*b+y+z ≤ 6) (hc : a+b+z ≤ 4) :
    x+y+a+b+z+(x+y-1) ≤ 4+x+y := by
  omega

theorem fractional_path {x y a b t u v : ℝ}
    (ht : t ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1)
    (h1 : x+a+t ≤ 2) (h2 : a+b+u ≤ 2) (h3 : b+y+v ≤ 2) :
    x+y+a+b+t+u+v ≤ 4+min 1 (x+y) := by
  rcases le_total 1 (x+y) with h|h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

theorem cycle_cap {p z m : ℝ} (hb : z ≤ 2*m) (h : 2*p+z ≤ 4*m) :
    p+z ≤ 3*m ∧ (p+z=3*m → z=2*m ∧ p=m) := by
  constructor
  · linarith
  · intro he
    constructor <;> linarith

theorem exact_link {u v z : ℕ} (h : u+v+z=2) (hb : z=1) : u+v=1 := by
  omega

theorem alternating {x y z : ℕ} (h : x+y=1) (k : y+z=1) : x=z := by
  omega

theorem true_loss {n s bad : ℕ} (h : s+bad ≤ 54*n) (hb : n < 9*bad) :
    486*s < 485*(54*n) := by
  omega

theorem narrower {n s : ℕ} (h : 486*s < 485*(54*n)) :
    s < 54*n-n/18 := by
  omega

theorem all_signs : (6:ℕ)^6 < 16*5^5 := by norm_num

theorem boundary_growth {v f b : ℕ} (hm : 9*f < 5*v) (ho : 2*v ≤ 3*f+b) :
    3*f < 5*b := by omega

theorem small_rep {f b d : ℕ} (h : 3*f < 5*b) (hb : b ≤ 2*d) :
    f ≤ 4*d := by omega

end RowPacking
