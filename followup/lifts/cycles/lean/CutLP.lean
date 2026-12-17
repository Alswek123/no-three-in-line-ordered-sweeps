import CutLoad
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CutBoard

set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

open Finset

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

theorem block_cap {G : Finset Point} {w : Point → ℝ} (hw : Feasible G w)
    {g : Block} (hg : g.ok = true) (hG : ∀ p ∈ g.pts, p ∈ G) :
    (g.pts.map w).sum ≤ 6 := by
  have ha : g.a ∈ G := hG _ (by simp [Block.pts])
  have hb : g.b ∈ G := hG _ (by simp [Block.pts])
  have hc : g.c ∈ G := hG _ (by simp [Block.pts])
  have hd : g.d ∈ G := hG _ (by simp [Block.pts])
  have hu : g.u ∈ G := hG _ (by simp [Block.pts])
  have hv : g.v ∈ G := hG _ (by simp [Block.pts])
  have hW : g.w ∈ G := hG _ (by simp [Block.pts])
  have hz : g.z ∈ G := hG _ (by simp [Block.pts])
  simp only [Block.ok, Bool.and_eq_true] at hg
  have h1 := cap_three hw hg.1.1.1 ha hc hu
  have h2 := cap_three hw hg.1.1.2 ha hd hv
  have h3 := cap_three hw hg.1.2 hb hc hW
  have h4 := cap_three hw hg.2 hb hd hz
  simp only [Block.pts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith only [h1,h2,h3,h4,(hw.1 _ hu).2,(hw.1 _ hv).2,(hw.1 _ hW).2,(hw.1 _ hz).2]

theorem all_caps {G : Finset Point} {w : Point → ℝ} (hw : Feasible G w)
    {l : List Block} (hl : l.all Block.ok = true) (hG : ∀ p ∈ blocks l, p ∈ G) :
    ((blocks l).map w).sum ≤ 6 * (l.length : ℝ) := by
  induction l with
  | nil => simp [blocks]
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [blocks, List.flatMap_cons, List.mem_append] at hG
    have hu := block_cap hw hl.1 (fun q hq => hG _ (Or.inl hq))
    have hv := ih hl.2 (fun q hq => hG _ (Or.inr hq))
    simp only [blocks,List.flatMap_cons,List.map_append,List.sum_append, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    unfold blocks at hv
    linarith only [hu,hv]

end CutBoard
