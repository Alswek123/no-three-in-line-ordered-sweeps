import CutBlocks

namespace CutBoard

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

def edge00 : Block := ⟨(442,166), (188,68), (418,214), (276,172), (438,174), (359,169), (303,141), (232,120)⟩
def edge01 : Block := ⟨(430,214), (192,200), (442,190), (212,116), (434,206), (321,165), (317,195), (202,158)⟩
def edge02 : Block := ⟨(434,198), (0,408), (442,214), (228,324), (438,206), (331,261), (221,311), (190,338)⟩
def edge03 : Block := ⟨(102,6), (44,44), (78,54), (320,440), (82,46), (211,223), (61,49), (274,374)⟩
def edge04 : Block := ⟨(72,36), (150,18), (84,12), (246,30), (80,20), (159,33), (117,15), (214,26)⟩
def edge05 : Block := ⟨(66,18), (452,64), (82,26), (460,96), (74,22), (263,57), (267,45), (456,80)⟩
def edge06 : Block := ⟨(470,258), (256,472), (464,348), (148,292), (468,288), (309,275), (360,410), (166,322)⟩
def edge07 : Block := ⟨(462,318), (460,60), (482,258), (448,84), (472,288), (455,201), (471,159), (456,68)⟩
def edge08 : Block := ⟨(458,258), (120,324), (446,438), (6,366), (448,408), (232,312), (283,381), (44,352)⟩
def edge09 : Block := ⟨(288,16), (6,106), (0,16), (126,162), (48,16), (207,89), (3,61), (66,134)⟩
def edge10 : Block := ⟨(282,94), (460,24), (138,94), (436,72), (234,94), (359,83), (299,59), (440,64)⟩
def edge11 : Block := ⟨(296,340), (52,460), (350,382), (52,436), (332,368), (174,388), (201,421), (52,444)⟩
def edge12 : Block := ⟨(318,366), (84,0), (338,346), (276,24), (328,356), (297,195), (211,173), (116,4)⟩
def edge13 : Block := ⟨(254,334), (12,324), (362,418), (80,352), (272,348), (167,343), (187,371), (46,338)⟩
def edge14 : Block := ⟨(48,436), (128,80), (64,484), (266,278), (56,460), (157,357), (96,282), (174,146)⟩
def edge15 : Block := ⟨(40,436), (18,238), (40,388), (354,142), (40,428), (197,289), (29,313), (74,222)⟩
def edge16 : Block := ⟨(180,124), (268,472), (12,172), (214,382), (124,140), (197,253), (140,322), (250,442)⟩
def edge17 : Block := ⟨(192,20), (228,412), (216,36), (280,472), (204,28), (236,246), (222,224), (254,442)⟩

def catalogue : List Block := [
  edge00, edge01, edge02, edge03, edge04, edge05,
  edge06, edge07, edge08, edge09, edge10, edge11,
  edge12, edge13, edge14, edge15, edge16, edge17]

def board : Finset Point := (blocks catalogue).toFinset

theorem distinct_board : (blocks catalogue).Nodup := by decide +kernel

theorem board_card : board.card = 144 := by
  rw [board, List.toFinset_card_of_nodup distinct_board]
  rfl

theorem valid_blocks : catalogue.all Block.ok = true := by decide +kernel

theorem checked_size : (blocks catalogue).all
    (fun p => decide (p.1 < 485 ∧ p.2 < 485 ∧ (p.1+p.2) % 2 = 0)) = true := by
  decide +kernel

theorem valid_board : ∀ p ∈ board, p.1 < 485 ∧ p.2 < 485 ∧ (p.1+p.2) % 2 = 0 := by
  have h := checked_size
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  simpa only [board, List.mem_toFinset] using h

theorem distinct_witness : witness.Nodup := by decide +kernel

theorem inside : witness.all (fun p => (blocks catalogue).contains p) = true := by
  decide +kernel

theorem witness_subset : witness.toFinset ⊆ board := by
  intro p hp
  have h := inside
  rw [List.all_eq_true] at h
  exact List.mem_toFinset.mpr (by simpa using h p (List.mem_toFinset.mp hp))

theorem witness_card : witness.toFinset.card = 107 := by
  rw [List.toFinset_card_of_nodup distinct_witness]
  rfl

end CutBoard
