import RankAttach
namespace Board.Rank
set_option maxHeartbeats 90000000
set_option maxRecDepth 110000

theorem b10 : block inverse 30 [atom30, atom31, atom32] = true :=
  by decide +kernel

theorem b11 : block inverse 33 [atom33, atom34, atom35] = true :=
  by decide +kernel

theorem b12 : block inverse 36 [atom36, atom37, atom38] = true :=
  by decide +kernel

theorem b13 : block inverse 39 [atom39, atom40, atom41] = true :=
  by decide +kernel

theorem b14 : block inverse 42 [atom42, atom43, atom44] = true :=
  by decide +kernel

end Board.Rank
