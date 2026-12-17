import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RowPacking

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open Finset

abbrev Point := ℕ × ℕ

def det (a b c : Point) : ℕ := a.1 * b.2 + b.1 * c.2 + c.1 * a.2

def Aligned (a b c : Point) : Prop := det a b c = det b a c

def Legal (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬Aligned a b c

def hit (p q r : Point) : Bool :=
  (p != q) && (p != r) && (q != r) && (det p q r == det q p r)

def wt (S : Finset Point) (p : Point) : ℕ := if p ∈ S then 1 else 0

theorem wt_le (S : Finset Point) (p : Point) : wt S p ≤ 1 := by
  unfold wt
  split <;> omega

theorem hit_le {S : Finset Point} (h : Legal S) {p q r : Point} (hh : hit p q r = true) :
    wt S p + wt S q + wt S r ≤ 2 := by
  simp only [hit, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hh
  unfold wt
  split <;> split <;> split
  all_goals first | omega | exact False.elim (h p (by assumption) q (by assumption) r (by assumption)
    hh.1.1.1 hh.1.1.2 hh.1.2 hh.2)

theorem total_weight (S : Finset Point) (l : List Point) (hl : l.Nodup)
    (hs : S ⊆ l.toFinset) : (l.map (wt S)).sum = S.card := by
  classical
  rw [← List.sum_toFinset _ hl]
  simp [wt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]

def Flat (T : Finset Point) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, Aligned a b c

def Feasible (G : Finset Point) (w : Point → ℝ) : Prop :=
  (∀ p ∈ G, 0 ≤ w p ∧ w p ≤ 1) ∧
  ∀ T ⊆ G, Flat T → ∑ p ∈ T, w p ≤ 2

theorem flat_three {p q r : Point} (h : hit p q r = true) :
    Flat {p,q,r} := by
  simp only [hit, Bool.and_eq_true, beq_iff_eq] at h
  have hh := h.2
  unfold det at hh
  intro x hx y hy z hz
  simp only [mem_insert, mem_singleton] at hx hy hz
  unfold Aligned det
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl <;> omega

theorem cap_three {G : Finset Point} {w : Point → ℝ} (hw : Feasible G w)
    {p q r : Point} (h : hit p q r = true) (hp : p ∈ G) (hq : q ∈ G) (hr : r ∈ G) :
    w p + w q + w r ≤ 2 := by
  have hu : ({p,q,r} : Finset Point) ⊆ G := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have hs := hw.2 _ hu (flat_three h)
  simp only [hit, Bool.and_eq_true, bne_iff_ne] at h
  simpa [h.1.1.1, h.1.1.2, h.1.2, add_assoc] using hs

end RowPacking
