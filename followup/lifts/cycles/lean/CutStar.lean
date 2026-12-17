import CutBlocks

namespace CutBoard

set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

def Block.mark (g : Block) (S : Finset Point) : Bool := decide (wt S g.a = 1)
def Block.pick (g : Block) (i b : Bool) : Point := if b then g.posOf i else g.negOf i

theorem present {S : Finset Point} {g : Block} (hg : Agree S g) (i : Bool) :
    wt S (g.pick i (g.mark S)) = 1 := by
  have hm := wt_le S g.a
  unfold Agree at hg
  cases i <;> simp only [Block.mark, Block.pick, Block.posOf, Block.negOf, decide_eq_true_eq,
    Bool.false_eq_true, if_false, if_true] <;> split <;> omega

def bools : List Bool := [false,true]

def link (x y z : Block) (i j k s : Bool) : Bool :=
  bools.all fun a => bools.all fun b => bools.all fun c =>
     ((a ^^ b ^^ c) == s) || hit (x.pick i a) (y.pick j b) (z.pick k c)

theorem parity {S : Finset Point} (hs : Legal S)
    {x y z : Block} {i j k s : Bool} (hx : Agree S x) (hy : Agree S y) (hz : Agree S z)
    (h : link x y z i j k s = true) : (x.mark S ^^ y.mark S ^^ z.mark S) = s := by
  have hm (a : Bool) : a ∈ bools := by cases a <;> simp [bools]
  simp only [link,List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h _ (hm (x.mark S)) _ (hm (y.mark S)) _ (hm (z.mark S)) with he|he
  · exact he
  · have hv := hit_le hs he
    rw [present hx, present hy, present hz] at hv
    omega

theorem total_weight (S : Finset Point) (l : List Point) (hl : l.Nodup)
    (hs : S ⊆ l.toFinset) : (l.map (wt S)).sum = S.card := by
  classical
  rw [← List.sum_toFinset _ hl]
  simp [wt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]

theorem xor_drop (x y : Bool) : (x ^^ (x ^^ y)) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

end CutBoard
