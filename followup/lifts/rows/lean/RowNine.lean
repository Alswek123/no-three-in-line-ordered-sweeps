import RowDef

namespace RowPacking

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
open Finset

def line (p q : Point) (G : Finset Point) : Finset Point :=
  G.filter (fun r => det p q r = det q p r)

def test (G : Finset Point) (w : Point → ℕ) : Prop :=
  (∀ p ∈ G, w p ≤ 2) ∧
  ∀ p ∈ G, ∀ q ∈ G, p ≠ q → (∑ r ∈ line p q G, w r) ≤ 4

theorem on_flat {G : Finset Point} {w : Point → ℕ} (h : test G w)
    {T : Finset Point} (ht : T ⊆ G) (hf : Flat T) : (∑ p ∈ T, w p) ≤ 4 := by
  by_cases hex : ∃ p ∈ T, ∃ q ∈ T, p ≠ q
  · obtain ⟨p,hp,q,hq,hne⟩ := hex
    have hu : T ⊆ line p q G := by
      intro r hr
      exact mem_filter.mpr ⟨ht hr, hf p hp q hq r hr⟩
    exact le_trans (sum_le_sum_of_subset hu) (h.2 p (ht hp) q (ht hq) hne)
  · have hh : T.card ≤ 1 := card_le_one.mpr (by
      intro p hp q hq
      exact by_contradiction (fun h => hex ⟨p,hp,q,hq,h⟩))
    calc
      (∑ p ∈ T, w p) ≤ ∑ _p ∈ T, 2 := sum_le_sum (fun i hi => h.1 _ (ht hi))
      _ = T.card * 2 := by simp
      _ ≤ 4 := by omega

theorem to_lp {G : Finset Point} {w : Point → ℕ} (h : test G w) :
    Feasible G (fun p => (w p : ℝ)/2) := by
  constructor
  · intro p hp
    have he : (w p : ℝ) ≤ 2 := by exact_mod_cast h.1 p hp
    have h0 : (0:ℝ) ≤ w p := Nat.cast_nonneg _
    constructor <;> linarith
  · intro T ht hf
    have he : (∑ i ∈ T, (w i : ℝ)) ≤ 4 := by exact_mod_cast on_flat h ht hf
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    linarith

def points : List Point := [(0,0),(1,7),(2,4),(3,1),(4,6),(5,3),(6,2),(7,5),(8,8)]
def board : Finset Point := points.toFinset
def picks : Finset Point := {(0,0),(1,7),(2,4),(4,6),(5,3),(8,8)}
def cost (p : Point) : ℕ := if p.1 ∈ ([1,3,6,7] : List ℕ) then 1 else 2

theorem distinct : points.Nodup := by decide +kernel
theorem monochrome :
    ∀ p ∈ board, p.1 < 9 ∧ p.2 < 9 ∧ (p.1+p.2)%2 = 0 := by
  unfold board points
  decide +kernel
theorem proj_first : board.image Prod.fst = range 9 := by decide +kernel
theorem proj_second : board.image Prod.snd = range 9 := by decide +kernel
theorem size : board.card = 9 := by decide +kernel
theorem in_board : picks ⊆ board := by decide +kernel
theorem pick_size : picks.card = 6 := by decide +kernel
theorem pick_free : Legal picks := by
  unfold Legal picks Aligned
  decide +kernel
theorem cost_test : test board cost := by
  unfold test board points
  decide +kernel
theorem lp_sum : (∑ p ∈ board, (cost p : ℝ) / 2) = 7 := by
  have hh : (∑ p ∈ board, cost p) = 14 := by decide +kernel
  have he : (∑ p ∈ board, (cost p : ℝ)) = 14 := by exact_mod_cast hh
  simp only [div_eq_mul_inv, ← Finset.sum_mul, he]
  norm_num

end RowPacking
