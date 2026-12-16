import RankAttach
namespace Board.Rank
set_option maxHeartbeats 90000000
set_option maxRecDepth 110000

theorem b5 : block inverse 15 [atom15, atom16, atom17] = true :=
  by decide +kernel

theorem b6 : block inverse 18 [atom18, atom19, atom20] = true :=
  by decide +kernel

theorem b7 : block inverse 21 [atom21, atom22, atom23] = true :=
  by decide +kernel

theorem b8 : block inverse 24 [atom24, atom25, atom26] = true :=
  by decide +kernel

theorem b9 : block inverse 27 [atom27, atom28, atom29] = true :=
  by decide +kernel

end Board.Rank
