import CyclicPaint

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Cross
local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem tint {u v : Poly5} {g : Paint} (k : proper u v g) (a : Col) :
    proper u v (fun i => g i+a) :=
  fun i j h e => k i j h (add_right_cancel e)

theorem impossible {f : Col × Five → Col × Five} (h : Separated (west f) (east f))
    {r : Chart Five} {u v w : Poly5}
    (a : Represents f r 0 u) (b : Represents f r 1 v) (c : Represents f r 2 w)
    (bad : ban5 u v w) : False := by
  have ij : (0 : Col) ≠ 1 := by decide
  have ik : (0 : Col) ≠ 2 := by decide
  have jk : (1 : Col) ≠ 2 := by decide
  let X := tagged f r.t 0
  let Y := tagged f r.t 1
  let Z := tagged f r.t 2
  let m := -(X 0)
  let n := -(Y 0)
  have t := anyPaint (fun i => X i+m) (add_neg_cancel _)
    (tint (coloring h ij a b) m) (tint (coloring h ik a c) m) bad
  have s := anyPaint (fun i => Y i+n) (add_neg_cancel _)
    (tint (coloring h ij.symm b a) n) (tint (coloring h jk b c) n) t
  obtain ⟨x,y,z,det5,det3⟩ := anyPaint (fun i => Z i+(2*n-m)) rfl
    (tint (coloring h ik.symm c a) _) (tint (coloring h jk.symm c b) _) (s _)
  apply h (0,x+r.t) (1,y+r.t) (2,z+r.t) (by simp [ij]) (by simp [ik]) (by simp [jk])
  · change det (0,X x) (1,Y y) (2,Z z) = 0
    unfold det at det3 ⊢
    dsimp only at det3 ⊢
    linear_combination det3
  rw [transform a b c,det5,mul_zero]

theorem blocked5 (test : ∀ a c : Five, block5 a c) : ¬ ExistsGraph 15 := by
  intro g
  obtain ⟨f,h⟩ := crt_graph (p:=3) (q:=5) (by decide) g
  have odd : Odd (Fintype.card (ZMod 5)) := by rw [ZMod.card];exact ⟨2,rfl⟩
  have size : Fintype.card (ZMod 3) + 1 < Fintype.card (ZMod 5) := by
    rw [ZMod.card,ZMod.card];decide
  have ij : (0:ZMod 3) ≠ 1 := by decide
  have ik : (0:ZMod 3) ≠ 2 := by decide
  have jk : (1:ZMod 3) ≠ 2 := by decide
  obtain ⟨r,a,c,hr,ha,u,v,hv⟩ := standard h ij odd size
  obtain ⟨d,e,k,hd,w⟩ := extra h odd 2 hr
  have inj := h.east_inj odd size
  exact impossible h u v w (test a c ha hv d hd e k (distinct inj ik u w) (distinct inj jk v w))
end Cross

end CyclicTriples
