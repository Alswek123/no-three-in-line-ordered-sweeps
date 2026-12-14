import Lattice
namespace Board.Short

-- Each pair of checks is reduced by the Lean kernel.
def g0 : Band := ⟨1,2,2,1700000000000000000000002,1,0,1,1,2,2⟩
theorem pass0 : g0.window ∧ g0.checked := by
  constructor <;> decide +kernel

def g1 : Band := ⟨2,4,2,850000000000000000000004,2,1,3,2,2,2⟩
theorem pass1 : g1.window ∧ g1.checked := by
  constructor <;> decide +kernel

def g2 : Band := ⟨4,8,3,425000000000000000000008,2,1,3,2,3,2⟩
theorem pass2 : g2.window ∧ g2.checked := by
  constructor <;> decide +kernel

def g3 : Band := ⟨8,16,4,212500000000000000000016,8,5,3,2,2,2⟩
theorem pass3 : g3.window ∧ g3.checked := by
  constructor <;> decide +kernel

def g4 : Band := ⟨16,32,6,106250000000000000000032,41,26,11,7,2,1⟩
theorem pass4 : g4.window ∧ g4.checked := by
  constructor <;> decide +kernel

def g5 : Band := ⟨32,64,8,53125000000000000000064,41,26,11,7,1,2⟩
theorem pass5 : g5.window ∧ g5.checked := by
  constructor <;> decide +kernel

def g6 : Band := ⟨64,128,12,26562500000000000000128,41,26,11,7,1,5⟩
theorem pass6 : g6.window ∧ g6.checked := by
  constructor <;> decide +kernel

def g7 : Band := ⟨128,256,16,13281250000000000000256,41,26,585,371,1,5⟩
theorem pass7 : g7.window ∧ g7.checked := by
  constructor <;> decide +kernel

def g8 : Band := ⟨256,512,23,6640625000000000000512,41,26,585,371,1,3⟩
theorem pass8 : g8.window ∧ g8.checked := by
  constructor <;> decide +kernel

def g9 : Band := ⟨512,1024,32,3320312500000000001024,41,26,585,371,2,2⟩
theorem pass9 : g9.window ∧ g9.checked := by
  constructor <;> decide +kernel

def g10 : Band := ⟨1024,2048,46,1660156250000000002048,626,397,1211,768,2,2⟩
theorem pass10 : g10.window ∧ g10.checked := by
  constructor <;> decide +kernel

def g11 : Band := ⟨2048,4096,64,830078125000000004096,4259,2701,1211,768,2,2⟩
theorem pass11 : g11.window ∧ g11.checked := by
  constructor <;> decide +kernel

def g12 : Band := ⟨4096,8192,91,415039062500000008192,4259,2701,1211,768,1,3⟩
theorem pass12 : g12.window ∧ g12.checked := by
  constructor <;> decide +kernel

def g13 : Band := ⟨8192,16384,128,207519531250000016384,4259,2701,1211,768,0,6⟩
theorem pass13 : g13.window ∧ g13.checked := by
  constructor <;> decide +kernel

def g14 : Band := ⟨16384,32768,182,103759765625000032768,4259,2701,1211,768,0,12⟩
theorem pass14 : g14.window ∧ g14.checked := by
  constructor <;> decide +kernel

def g15 : Band := ⟨32768,65536,256,51879882812500065536,4259,2701,312118,197941,0,10⟩
theorem pass15 : g15.window ∧ g15.checked := by
  constructor <;> decide +kernel

def g16 : Band := ⟨65536,131072,363,25939941406250131072,4259,2701,312118,197941,0,5⟩
theorem pass16 : g16.window ∧ g16.checked := by
  constructor <;> decide +kernel

def g17 : Band := ⟨131072,262144,512,12969970703125262144,4259,2701,312118,197941,1,2⟩
theorem pass17 : g17.window ∧ g17.checked := by
  constructor <;> decide +kernel

def g18 : Band := ⟨262144,524288,725,6484985351563024288,4259,2701,312118,197941,2,1⟩
theorem pass18 : g18.window ∧ g18.checked := by
  constructor <;> decide +kernel

def g19 : Band := ⟨524288,1048576,1024,3242492675782298576,4259,2701,312118,197941,5,1⟩
theorem pass19 : g19.window ∧ g19.checked := by
  constructor <;> decide +kernel

def g20 : Band := ⟨1048576,2097152,1449,1621246337892722152,2501203,1586229,312118,197941,3,1⟩
theorem pass20 : g20.window ∧ g20.checked := by
  constructor <;> decide +kernel

def g21 : Band := ⟨2097152,4194304,2048,810623168949506804,2501203,1586229,312118,197941,2,2⟩
theorem pass21 : g21.window ∧ g21.checked := by
  constructor <;> decide +kernel

def g22 : Band := ⟨4194304,8388608,2897,405311584481044858,2501203,1586229,5314524,3370399,2,2⟩
theorem pass22 : g22.window ∧ g22.checked := by
  constructor <;> decide +kernel

def g23 : Band := ⟨8388608,16777216,4096,202655792253105341,13130251,8327027,5314524,3370399,3,2⟩
theorem pass23 : g23.window ∧ g23.checked := by
  constructor <;> decide +kernel

def g24 : Band := ⟨16777216,33554432,5793,115096569094833729,13130251,8327027,18444775,11697426,3,1⟩
theorem pass24 : g24.window ∧ g24.checked := by
  constructor <;> decide +kernel

def g25 : Band := ⟨33554432,67108864,8192,81380208400442198,13130251,8327027,18444775,11697426,6,1⟩
theorem pass25 : g25.window ∧ g25.checked := by
  constructor <;> decide +kernel

def g26 : Band := ⟨67108864,134217728,11586,57548284664857377,271357101,172090991,18444775,11697426,10,1⟩
theorem pass26 : g26.window ∧ g26.checked := by
  constructor <;> decide +kernel

def g27 : Band := ⟨134217728,268435456,16384,40690104435102123,271357101,172090991,18444775,11697426,7,2⟩
theorem pass27 : g27.window ∧ g27.checked := by
  constructor <;> decide +kernel

def g28 : Band := ⟨268435456,536870912,23171,28772901038757916,271357101,172090991,18444775,11697426,5,3⟩
theorem pass28 : g28.window ∧ g28.checked := by
  constructor <;> decide +kernel

def g29 : Band := ⟨536870912,1073741824,32768,20345053157075158,271357101,172090991,18444775,11697426,5,6⟩
theorem pass29 : g29.window ∧ g29.checked := by
  constructor <;> decide +kernel

def g30 : Band := ⟨1073741824,2147483648,46341,14386141957568945,271357101,172090991,832516078,527970399,6,8⟩
theorem pass30 : g30.window ∧ g30.checked := by
  constructor <;> decide +kernel

def g31 : Band := ⟨2147483648,4294967296,65536,10172530336633963,271357101,172090991,832516078,527970399,9,6⟩
theorem pass31 : g31.window ∧ g31.checked := by
  constructor <;> decide +kernel

theorem locate {n : ℤ} (lo : 1 ≤ n) (hi : n ≤ 4294967296) :
    ∃ v : Band, (v.window ∧ v.checked) ∧ v.lo ≤ n ∧ n ≤ v.hi := by
  by_cases h0 : n ≤ 2
  · exact ⟨g0,pass0,show 1 ≤ n by omega,h0⟩
  by_cases h1 : n ≤ 4
  · exact ⟨g1,pass1,show 2 ≤ n by omega,h1⟩
  by_cases h2 : n ≤ 8
  · exact ⟨g2,pass2,show 4 ≤ n by omega,h2⟩
  by_cases h3 : n ≤ 16
  · exact ⟨g3,pass3,show 8 ≤ n by omega,h3⟩
  by_cases h4 : n ≤ 32
  · exact ⟨g4,pass4,show 16 ≤ n by omega,h4⟩
  by_cases h5 : n ≤ 64
  · exact ⟨g5,pass5,show 32 ≤ n by omega,h5⟩
  by_cases h6 : n ≤ 128
  · exact ⟨g6,pass6,show 64 ≤ n by omega,h6⟩
  by_cases h7 : n ≤ 256
  · exact ⟨g7,pass7,show 128 ≤ n by omega,h7⟩
  by_cases h8 : n ≤ 512
  · exact ⟨g8,pass8,show 256 ≤ n by omega,h8⟩
  by_cases h9 : n ≤ 1024
  · exact ⟨g9,pass9,show 512 ≤ n by omega,h9⟩
  by_cases h10 : n ≤ 2048
  · exact ⟨g10,pass10,show 1024 ≤ n by omega,h10⟩
  by_cases h11 : n ≤ 4096
  · exact ⟨g11,pass11,show 2048 ≤ n by omega,h11⟩
  by_cases h12 : n ≤ 8192
  · exact ⟨g12,pass12,show 4096 ≤ n by omega,h12⟩
  by_cases h13 : n ≤ 16384
  · exact ⟨g13,pass13,show 8192 ≤ n by omega,h13⟩
  by_cases h14 : n ≤ 32768
  · exact ⟨g14,pass14,show 16384 ≤ n by omega,h14⟩
  by_cases h15 : n ≤ 65536
  · exact ⟨g15,pass15,show 32768 ≤ n by omega,h15⟩
  by_cases h16 : n ≤ 131072
  · exact ⟨g16,pass16,show 65536 ≤ n by omega,h16⟩
  by_cases h17 : n ≤ 262144
  · exact ⟨g17,pass17,show 131072 ≤ n by omega,h17⟩
  by_cases h18 : n ≤ 524288
  · exact ⟨g18,pass18,show 262144 ≤ n by omega,h18⟩
  by_cases h19 : n ≤ 1048576
  · exact ⟨g19,pass19,show 524288 ≤ n by omega,h19⟩
  by_cases h20 : n ≤ 2097152
  · exact ⟨g20,pass20,show 1048576 ≤ n by omega,h20⟩
  by_cases h21 : n ≤ 4194304
  · exact ⟨g21,pass21,show 2097152 ≤ n by omega,h21⟩
  by_cases h22 : n ≤ 8388608
  · exact ⟨g22,pass22,show 4194304 ≤ n by omega,h22⟩
  by_cases h23 : n ≤ 16777216
  · exact ⟨g23,pass23,show 8388608 ≤ n by omega,h23⟩
  by_cases h24 : n ≤ 33554432
  · exact ⟨g24,pass24,show 16777216 ≤ n by omega,h24⟩
  by_cases h25 : n ≤ 67108864
  · exact ⟨g25,pass25,show 33554432 ≤ n by omega,h25⟩
  by_cases h26 : n ≤ 134217728
  · exact ⟨g26,pass26,show 67108864 ≤ n by omega,h26⟩
  by_cases h27 : n ≤ 268435456
  · exact ⟨g27,pass27,show 134217728 ≤ n by omega,h27⟩
  by_cases h28 : n ≤ 536870912
  · exact ⟨g28,pass28,show 268435456 ≤ n by omega,h28⟩
  by_cases h29 : n ≤ 1073741824
  · exact ⟨g29,pass29,show 536870912 ≤ n by omega,h29⟩
  by_cases h30 : n ≤ 2147483648
  · exact ⟨g30,pass30,show 1073741824 ≤ n by omega,h30⟩
  exact ⟨g31,pass31,show 2147483648 ≤ n by omega,hi⟩
end Board.Short
