import PairGrid

namespace PairTest
/-- A finite closed-interval cover. A single tile is certified by one finite
test. Adjacent tiles can be joined at an exactly matching endpoint. -/
inductive Tiled : Int → Int → Prop where
  | one (g : Grid) (p : Panel) (a : g.ok = true) (b : g.test p = true) :
      Tiled p.lo p.hi
  | join {l m h : Int} : Tiled l m → Tiled m h → Tiled l h

def Coverage := Tiled 80970000000 500000000000
end PairTest
