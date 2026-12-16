import RankAttach
namespace Board.Rank
set_option maxHeartbeats 90000000
set_option maxRecDepth 110000

theorem b35 : block inverse 105 [atom105, atom106, atom107] = true :=
  by decide +kernel

theorem b36 : block inverse 108 [atom108, atom109, atom110] = true :=
  by decide +kernel

theorem b37 : block inverse 111 [atom111, atom112, atom113] = true :=
  by decide +kernel

theorem b38 : block inverse 114 [atom114, atom115, atom116] = true :=
  by decide +kernel

theorem b39 : block inverse 117 [atom117, atom118, atom119] = true :=
  by decide +kernel

end Board.Rank
