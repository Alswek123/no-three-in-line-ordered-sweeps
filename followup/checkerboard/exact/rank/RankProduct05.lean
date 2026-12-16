import RankAttach
namespace Board.Rank
set_option maxHeartbeats 90000000
set_option maxRecDepth 110000

theorem b20 : block inverse 60 [atom60, atom61, atom62] = true :=
  by decide +kernel

theorem b21 : block inverse 63 [atom63, atom64, atom65] = true :=
  by decide +kernel

theorem b22 : block inverse 66 [atom66, atom67, atom68] = true :=
  by decide +kernel

theorem b23 : block inverse 69 [atom69, atom70, atom71] = true :=
  by decide +kernel

theorem b24 : block inverse 72 [atom72, atom73, atom74] = true :=
  by decide +kernel

end Board.Rank
