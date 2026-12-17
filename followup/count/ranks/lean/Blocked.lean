import Atlas

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]

variable {I : Type} {L : Atlas V I} {F : Family V}

namespace Atlas
variable {A : Finset V} {r x y : V} {j : ℕ} {i : I}

omit [Fintype V] in
theorem legal.reject (hl : L.legal F) (hi : i ∈ L.J) (ha : r ∈ A)
    (hr : r ∈ L.line i) (hx : x ∈ L.line i) (hy : y ∈ L.line i)
    (rx : r ≠ x) (ry : r ≠ y) (xy : x ≠ y) :
    F.nextProb A x y = 0 := by
  by_contra hn
  have hs : 0 < F.count (insert y (insert x A)) := (F.nonneg _).lt_of_ne (by
    intro e
    apply hn
    simp [Family.nextProb, Family.prob, Family.hits, ← e])
  obtain ⟨T,hT,ss⟩ := F.support.mp hs
  exact hl T hT i hi r (ss (mem_insert_of_mem (mem_insert_of_mem ha)))
    x (ss (mem_insert_of_mem (mem_insert_self _ _))) y (ss (mem_insert_self _ _))
    hr hx hy rx ry xy

omit [Fintype V] in
theorem legal.only (hl : L.legal F) (hi : i ∈ L.J) (ha : r ∈ A)
    (hr : r ∈ L.line i) (hx : x ∈ L.line i) (hp : 0 < F.prob A x)
    {s : V} (hs : s ∈ A) (hsl : s ∈ L.line i) : s = r := by
  by_contra hn
  have hg : 0 < F.count (insert x A) := (F.nonneg _).lt_of_ne (by
    intro e
    exact hp.ne' (by simp [Family.prob,Family.hits,← e]))
  obtain ⟨T,hT,st⟩ := F.support.mp hg
  exact hl T hT i hi s (st (mem_insert_of_mem hs)) r (st (mem_insert_of_mem ha))
    x (st (mem_insert_self _ _)) hsl hr hx hn
    (fun e => F.fresh hp (e ▸ hs)) (fun e => F.fresh hp (e ▸ ha))

theorem legal.link_bound (hl : L.legal F) (a : F.Valid A j) (hj : j+1 < F.m)
    (x y : V) :
    ∑ i ∈ L.J, ∑ r ∈ A, link (F.prob A) (L.line i) r x y ≤
    bill (F.prob A) (F.nextProb A) x y := by
  classical
  have h := F.law a hj
  rcases (h.nonneg x).eq_or_lt with hx | hx
  · simp [link, bill, ← hx]
  by_cases hex : ∃ i ∈ L.J, ∃ r ∈ A, r ∈ L.line i ∧ x ∈ L.line i ∧ y ∈ L.line i ∧
      r ≠ x ∧ r ≠ y ∧ x ≠ y
  · obtain ⟨i,hi,r,hr,ri,xi,yi,rx,ry,xy⟩ := hex
    rw [sum_eq_single_of_mem i hi]
    · rw [sum_eq_single_of_mem r hr]
      · rw [link, if_pos ⟨ri,xi,yi,rx,ry,xy⟩, bill,
          hl.reject hi hr ri xi yi rx ry xy, fee_zero]
      intro s hs ne
      exact if_neg fun e => ne (hl.only hi hr ri xi hx hs e.1)
    intro k hk ne
    exact sum_eq_zero fun s _ => if_neg fun e =>
      ne (L.shared hk hi xy e.2.1 e.2.2.1 xi yi)
  have hz : ∀ i ∈ L.J, ∑ r ∈ A, link (F.prob A) (L.line i) r x y = 0 :=
    fun i hi => sum_eq_zero fun r hr => if_neg fun e => hex ⟨i,hi,r,hr,e⟩
  rw [sum_eq_zero hz]
  exact h.cost _ _

def exposure (L : Atlas V I) (F : Family V) (A : Finset V) (r : V) :=
  L.cost (F.prob A) r

theorem legal.upper (hl : L.legal F) (a : F.Valid A j) (hj : j+1 < F.m) :
    Family.marked (L.exposure F) A ≤ F.diff A := by
  simp only [Family.marked, exposure, cost, danger]
  rw [F.diff_eq a hj]
  rw [sum_comm (s := A)]
  have rearr (i : I) :
      ∑ r ∈ A, ∑ x, ∑ y, link (F.prob A) (L.line i) r x y =
      ∑ x, ∑ y, ∑ r ∈ A, link (F.prob A) (L.line i) r x y := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [rearr]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun y _ => hl.link_bound a hj x y

theorem legal.mean_bound (hl : L.legal F) (hj : j+1+1 < F.m) :
    ((j:ℝ)+1) * F.expect j (F.recent (L.exposure F)) ≤ F.gap (j+1) := by
  rw [← F.symmetry, ← F.expect_diff]
  exact F.expect_mono (j+1) fun _ a => hl.upper a hj

end Atlas
end Reveal
