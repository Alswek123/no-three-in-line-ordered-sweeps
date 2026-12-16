import RankProduct01
import RankProduct02
import RankProduct03
import RankProduct04
import RankProduct05
import RankProduct06
import RankProduct07
import RankProduct08

namespace Board.Rank
set_option maxRecDepth 110000
set_option maxHeartbeats 15000000

structure Piece (i : Nat) (xs : List Atom) : Prop where
  ok : block inverse i xs = true

theorem lift {i : Nat} {xs : List Atom} (a : block inverse i xs = true) : Piece i xs :=
  ⟨a⟩

theorem join {xs ys : List Atom} {i : Nat}
    (a : Piece i xs) (b : Piece (i+xs.length) ys) : Piece i (xs ++ ys) :=
  ⟨attach a.ok b.ok⟩

theorem verified : Piece 0 atoms :=
  (join (join (join (join (join (lift b0) (lift b1)) (join (lift b2) (join (lift b3) (lift b4)))) (join (join (lift b5) (lift b6)) (join (lift b7) (join (lift b8) (lift b9))))) (join (join (join (lift b10) (lift b11)) (join (lift b12) (join (lift b13) (lift b14)))) (join (join (lift b15) (lift b16)) (join (lift b17) (join (lift b18) (lift b19)))))) (join (join (join (join (lift b20) (lift b21)) (join (lift b22) (join (lift b23) (lift b24)))) (join (join (lift b25) (lift b26)) (join (lift b27) (join (lift b28) (lift b29))))) (join (join (join (lift b30) (lift b31)) (join (lift b32) (join (lift b33) (lift b34)))) (join (join (lift b35) (lift b36)) (join (lift b37) (join (lift b38) (lift b39)))))))

#print axioms Board.Rank.verified
end Board.Rank
