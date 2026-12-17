import CutPoints
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CutBoard

set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

structure Block where
  a : Point
  b : Point
  c : Point
  d : Point
  u : Point
  v : Point
  w : Point
  z : Point

def hit (p q r : Point) : Bool :=
  (p != q) && (p != r) && (q != r) && (det p q r == det q p r)

def Block.ok (g : Block) : Bool :=
  hit g.a g.c g.u && hit g.a g.d g.v && hit g.b g.c g.w && hit g.b g.d g.z

def Block.pts (g : Block) : List Point := [g.a,g.b,g.c,g.d,g.u,g.v,g.w,g.z]

def Block.posOf (g : Block) (flip : Bool) : Point := if flip then g.b else g.a
def Block.negOf (g : Block) (flip : Bool) : Point := if flip then g.d else g.c

def wt (S : Finset Point) (p : Point) : ℕ := if p ∈ S then 1 else 0

def Block.mass (S : Finset Point) (g : Block) : ℕ :=
  ((g.pts).map (wt S)).sum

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

def Agree (S : Finset Point) (g : Block) : Prop :=
  wt S g.b = wt S g.a ∧ wt S g.c + wt S g.a = 1 ∧ wt S g.d + wt S g.a = 1

theorem block_bounds {S : Finset Point} (h : Legal S) {g : Block} (hg : g.ok = true) :
    g.mass S ≤ 6 ∧ (g.mass S = 6 → Agree S g) := by
  simp only [Block.ok, Bool.and_eq_true] at hg
  have h1 := hit_le h hg.1.1.1
  have h2 := hit_le h hg.1.1.2
  have h3 := hit_le h hg.1.2
  have h4 := hit_le h hg.2
  have hu := wt_le S g.u
  have hv := wt_le S g.v
  have hw := wt_le S g.w
  have hz := wt_le S g.z
  simp only [Block.mass, Block.pts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
     Agree]
  omega

def blocks (l : List Block) : List Point := l.flatMap Block.pts

def Good (S : Finset Point) (l : List Block) : Prop := ∀ g ∈ l, Agree S g

theorem many_bounds {S : Finset Point} (h : Legal S) {l : List Block}
    (hl : l.all Block.ok = true) :
    ((blocks l).map (wt S)).sum ≤ 6*l.length ∧
    (((blocks l).map (wt S)).sum = 6*l.length → Good S l) := by
  induction l with
  | nil => simp [blocks, Good]
  | cons g l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    obtain ⟨hb,he⟩ := block_bounds h hl.1
    obtain ⟨hb',he'⟩ := ih hl.2
    change (g.pts.map (wt S)).sum ≤ 6 at hb
    simp only [blocks, List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
    unfold blocks at hb'
    constructor
    · omega
    · intro e u hu
      rcases List.mem_cons.mp hu with rfl|hu'
      · apply he
        unfold Block.mass
        omega
      · exact he' (by unfold blocks; omega) u hu'

end CutBoard
