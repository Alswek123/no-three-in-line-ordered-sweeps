import RankAttach
namespace Board.Rank
set_option maxHeartbeats 90000000
set_option maxRecDepth 110000

theorem b0 : block inverse 0 [atom0, atom1, atom2] = true :=
  by decide +kernel

theorem b1 : block inverse 3 [atom3, atom4, atom5] = true :=
  by decide +kernel

theorem b2 : block inverse 6 [atom6, atom7, atom8] = true :=
  by decide +kernel

theorem b3 : block inverse 9 [atom9, atom10, atom11] = true :=
  by decide +kernel

theorem b4 : block inverse 12 [atom12, atom13, atom14] = true :=
  by decide +kernel

end Board.Rank
