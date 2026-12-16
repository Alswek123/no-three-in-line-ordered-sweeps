import RankAttach
namespace Board.Rank
set_option maxHeartbeats 90000000
set_option maxRecDepth 110000

theorem b30 : block inverse 90 [atom90, atom91, atom92] = true :=
  by decide +kernel

theorem b31 : block inverse 93 [atom93, atom94, atom95] = true :=
  by decide +kernel

theorem b32 : block inverse 96 [atom96, atom97, atom98] = true :=
  by decide +kernel

theorem b33 : block inverse 99 [atom99, atom100, atom101] = true :=
  by decide +kernel

theorem b34 : block inverse 102 [atom102, atom103, atom104] = true :=
  by decide +kernel

end Board.Rank
