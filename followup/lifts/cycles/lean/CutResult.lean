import CutData
import CutStar
import CutSlope

namespace CutBoard

set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

theorem node00 : link edge00 edge01 edge02 false false false false = true := by
  decide +kernel

theorem node01 : link edge03 edge04 edge05 false false false true = true := by
  decide +kernel

theorem node02 : link edge06 edge07 edge08 false false false true = true := by
  decide +kernel

theorem node03 : link edge00 edge09 edge10 true false false true = true := by
  decide +kernel

theorem node04 : link edge11 edge12 edge13 false false false true = true := by
  decide +kernel

theorem node05 : link edge11 edge14 edge15 true false false true = true := by
  decide +kernel

theorem node06 : link edge01 edge03 edge14 true true true true = true := by
  decide +kernel

theorem node07 : link edge09 edge15 edge16 true true false true = true := by
  decide +kernel

theorem node08 : link edge04 edge12 edge17 true true false true = true := by
  decide +kernel

theorem node09 : link edge06 edge16 edge17 true true true true = true := by
  decide +kernel

theorem node10 : link edge05 edge07 edge10 true true true true = true := by
  decide +kernel

theorem node11 : link edge02 edge08 edge13 true true true true = true := by
  decide +kernel

theorem parity_sum (e00 e01 e02 e03 e04 e05 e06 e07 e08 e09 e10 e11 e12 e13 e14 e15 e16 e17 : Bool) :
    ((e00 ^^ e01 ^^ e02) ^^
      (e03 ^^ e04 ^^ e05) ^^
      (e06 ^^ e07 ^^ e08) ^^
      (e00 ^^ e09 ^^ e10) ^^
      (e11 ^^ e12 ^^ e13) ^^
      (e11 ^^ e14 ^^ e15) ^^
      (e01 ^^ e03 ^^ e14) ^^
      (e09 ^^ e15 ^^ e16) ^^
      (e04 ^^ e12 ^^ e17) ^^
      (e06 ^^ e16 ^^ e17) ^^
      (e05 ^^ e07 ^^ e10) ^^
      (e02 ^^ e08 ^^ e13)) = false := by
    simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, Bool.xor_self,
      Bool.false_xor, Bool.xor_false, xor_drop]

theorem inconsistent {S : Finset Point} (hs : Legal S) (hg : Good S catalogue) : False := by
  have g00 := hg edge00 (by simp [catalogue])
  have g01 := hg edge01 (by simp [catalogue])
  have g02 := hg edge02 (by simp [catalogue])
  have g03 := hg edge03 (by simp [catalogue])
  have g04 := hg edge04 (by simp [catalogue])
  have g05 := hg edge05 (by simp [catalogue])
  have g06 := hg edge06 (by simp [catalogue])
  have g07 := hg edge07 (by simp [catalogue])
  have g08 := hg edge08 (by simp [catalogue])
  have g09 := hg edge09 (by simp [catalogue])
  have g10 := hg edge10 (by simp [catalogue])
  have g11 := hg edge11 (by simp [catalogue])
  have g12 := hg edge12 (by simp [catalogue])
  have g13 := hg edge13 (by simp [catalogue])
  have g14 := hg edge14 (by simp [catalogue])
  have g15 := hg edge15 (by simp [catalogue])
  have g16 := hg edge16 (by simp [catalogue])
  have g17 := hg edge17 (by simp [catalogue])
  have t00 := parity hs g00 g01 g02 node00
  have t01 := parity hs g03 g04 g05 node01
  have t02 := parity hs g06 g07 g08 node02
  have t03 := parity hs g00 g09 g10 node03
  have t04 := parity hs g11 g12 g13 node04
  have t05 := parity hs g11 g14 g15 node05
  have t06 := parity hs g01 g03 g14 node06
  have t07 := parity hs g09 g15 g16 node07
  have t08 := parity hs g04 g12 g17 node08
  have t09 := parity hs g06 g16 g17 node09
  have t10 := parity hs g05 g07 g10 node10
  have t11 := parity hs g02 g08 g13 node11
  have hh := congrArg₂ Bool.xor (congrArg₂ Bool.xor (congrArg₂ Bool.xor (congrArg₂ Bool.xor (congrArg₂ Bool.xor (congrArg₂ Bool.xor (congrArg₂ Bool.xor (congrArg₂ Bool.xor (congrArg₂ Bool.xor (congrArg₂ Bool.xor (congrArg₂ Bool.xor (t00) t01) t02) t03) t04) t05) t06) t07) t08) t09) t10) t11
  have he := parity_sum
    (edge00.mark S) (edge01.mark S) (edge02.mark S) (edge03.mark S) (edge04.mark S) (edge05.mark S) (edge06.mark S) (edge07.mark S) (edge08.mark S) (edge09.mark S) (edge10.mark S) (edge11.mark S) (edge12.mark S) (edge13.mark S) (edge14.mark S) (edge15.mark S) (edge16.mark S) (edge17.mark S)
  exact Bool.false_ne_true (he.symm.trans hh)

theorem upper {S : Finset Point} (hs : S ⊆ board) (hl : Legal S) : S.card ≤ 107 := by
  obtain ⟨h,e⟩ := many_bounds hl valid_blocks
  rw [total_weight S _ distinct_board hs] at h e
  have hz : catalogue.length = 18 := rfl
  rw [hz] at h e
  by_contra! bad
  exact inconsistent hl (e (by omega))

theorem exact_board :
    board.card = 144 ∧
    (∀ p ∈ board, p.1 < 485 ∧ p.2 < 485 ∧ (p.1+p.2) % 2 = 0) ∧
    (∃ S ⊆ board, Legal S ∧ S.card = 107) ∧
    ∀ S ⊆ board, Legal S → S.card ≤ 107 :=
  ⟨board_card, valid_board, ⟨_, witness_subset, witness_legal, witness_card⟩,
    fun _ hs hl => upper hs hl⟩

end CutBoard
