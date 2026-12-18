import MaxMass

namespace MCap
open Finset
noncomputable section

variable {p q m n k : ℕ}

def edge (p m : ℕ) := range (24*m) ∪ Ico (p-26*m) p

def exceptional (p q m n : ℕ) : Finset ℤ :=
  (edge p m ×ˢ range (n/p+1)).image fun i => ((q*i.1%p + p*i.2:ℕ):ℤ)

lemma exceptional_small (p q m n : ℕ) :
    (exceptional p q m n).card ≤ 50*m*(n/p+1) := by
  unfold exceptional
  refine card_image_le.trans ?_
  rw [card_product,card_range]
  apply Nat.mul_le_mul_right
  unfold edge
  apply (card_union_le _ _).trans
  rw [card_range,Nat.card_Ico]
  omega

lemma away [Fact p.Prime] {z : Pt} (hz : z ∈ board n) (out : z.1 ∉ exceptional p q m n)
    {ξ : ZMod p} (ex : (z.1:ZMod p) = (q:ZMod p)*ξ) : interior m ξ := by
  obtain ⟨lo,hi⟩ := (mem_board.mp hz).1
  have pos := (Fact.out : p.Prime).pos
  have h : (z.1.toNat:ZMod p) = ((q*ξ.val:ℕ):ZMod p) := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← ex,← Int.cast_natCast,Int.toNat_of_nonneg lo]
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_natCast] at e
  by_contra hn
  apply out
  refine mem_image.mpr ⟨(ξ.val,z.1.toNat/p),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · have := ξ.val_lt
    unfold interior at hn
    simp only [edge,mem_union,mem_range,mem_Ico]
    omega
  · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : z.1.toNat ≤ n)))
  · simp only [← e,Nat.mod_add_div,Int.toNat_of_nonneg lo]

lemma Frame.p_le (f : Frame p n) : p ≤ n := by
  have a := Nat.le_self_pow (by decide : 3 ≠ 0) p
  have b := f.lo
  omega

lemma size_bound (f : Frame p n) (sm : k*m ≤ p) (q : ℕ) :
    k*(2*m*p^2+2*(exceptional p q m n).card) ≤ 202*n := by
  have b : p*(n/p+1) ≤ 2*n := by
    rw [mul_add,mul_one]
    have := f.p_le
    have := Nat.mul_div_le n p
    omega
  have a : k*(exceptional p q m n).card ≤ 100*n := by
    calc
      _ ≤ k*(50*m*(n/p+1)) := Nat.mul_le_mul_left _ (exceptional_small p q m n)
      _ = 50*(k*m*(n/p+1)) := by ring
      _ ≤ 50*(2*n) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ sm).trans b)
      _ = _ := by ring
  have u : k*(2*m*p^2) ≤ 2*n := by
    calc
      _ = 2*(k*m*p^2) := by ring
      _ ≤ 2*(p*p^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ sm)
      _ = 2*p^3 := by ring
      _ ≤ _ := by have := f.lo; omega
  rw [mul_add,mul_left_comm k 2]
  omega

end
end MCap
