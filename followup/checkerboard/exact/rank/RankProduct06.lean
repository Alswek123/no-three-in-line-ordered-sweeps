import RankAttach
namespace Board.Rank
set_option maxHeartbeats 90000000
set_option maxRecDepth 110000

theorem b25 : block inverse 75 [atom75, atom76, atom77] = true :=
  by decide +kernel

theorem b26 : block inverse 78 [atom78, atom79, atom80] = true :=
  by decide +kernel

theorem b27 : block inverse 81 [atom81, atom82, atom83] = true :=
  by decide +kernel

theorem b28 : block inverse 84 [atom84, atom85, atom86] = true :=
  by decide +kernel

theorem b29 : block inverse 87 [atom87, atom88, atom89] = true :=
  by decide +kernel

end Board.Rank
