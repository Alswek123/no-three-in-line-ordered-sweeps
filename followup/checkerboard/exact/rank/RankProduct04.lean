import RankAttach
namespace Board.Rank
set_option maxHeartbeats 90000000
set_option maxRecDepth 110000

theorem b15 : block inverse 45 [atom45, atom46, atom47] = true :=
  by decide +kernel

theorem b16 : block inverse 48 [atom48, atom49, atom50] = true :=
  by decide +kernel

theorem b17 : block inverse 51 [atom51, atom52, atom53] = true :=
  by decide +kernel

theorem b18 : block inverse 54 [atom54, atom55, atom56] = true :=
  by decide +kernel

theorem b19 : block inverse 57 [atom57, atom58, atom59] = true :=
  by decide +kernel

end Board.Rank
