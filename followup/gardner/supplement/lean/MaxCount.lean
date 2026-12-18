import MaxMarks

namespace MCap
open Finset
noncomputable section
variable {p m n d : ℕ} [Fact p.Prime] {ξ ζ : ZMod p}

theorem outside_count (n : ℕ) (z : Pt) (ξ : ZMod p) (hz : ζ ≠ 0)
    (thin : 100*m ≤ p) (hd : 0 < d) (dm : 2*d ≤ m)
    (big : 1536*p^7*(16*d)^4 ≤ m^8) :
    m^2 ≤ 64*p*d*(marks n m z ξ ζ d).card := by
  obtain ⟨δ,hδ,hdiv⟩ := adjust hd ((24:ℤ)*m+liftBy p n z)
  let o : Plane p := ((lane n m z:ZMod p),((24*m+δ:ℕ):ZMod p))
  have many : (rect p m d).card ≤ 4*p*(marks n m z ξ ζ d).card := by
    apply arc_many ξ ζ o (rect p m d) hz (rect_large hd dm (by omega) big)
    intro x hx u hu v hv a
    obtain ⟨i,j,hi,hj,rfl⟩ := rect_spec hd hu
    obtain ⟨r,s,hr,hs,rfl⟩ := rect_spec hd hv
    let t := lane n m z+i+r
    let S := 24*m+δ+d*j+d*s
    have l := lane_le n m z
    have e : arc ξ ζ x = ((t:ZMod p),(S:ZMod p)) := by
      rw [a]
      ext <;> simp [o,t,S]
    obtain ⟨b,c,g⟩ := rise_arc e (by unfold t; omega) (by unfold S; omega) hx
    rw [b]
    refine mark_of (by unfold t; omega) (by unfold t; omega) (Or.inr c) g
      (by unfold wide S; omega) ?_
    convert hdiv (j+s) using 1
    unfold S
    push_cast
    ring
  exact (rect_lower hd dm (by omega : m ≤ p)).trans
    ((Nat.mul_le_mul_left (16*d) many).trans (by ring_nf; exact le_rfl))

def interior (m : ℕ) (ξ : ZMod p) : Prop := 24*m ≤ ξ.val ∧ ξ.val+26*m ≤ p

theorem central_count (n : ℕ) (z : Pt) (hξ : interior m ξ)
    (hd : 0 < d) (dm : 2*d ≤ m) :
    m^2 ≤ 64*p*d*(marks n m z ξ 0 d).card := by
  obtain ⟨δ,hδ,hdiv⟩ := adjust hd ((lane n m z:ℤ)+ξ.val+liftBy p n z)
  have l := lane_le n m z
  unfold interior at hξ
  have many : m/d ≤ (marks n m z ξ 0 d).card := by
    rw [← card_range (m/d)]
    apply card_le_card_of_injOn (fun i => lane n m z+δ+d*i)
    · intro i hi
      have a := step_lt (mem_range.mp hi)
      let t := lane n m z+δ+d*i
      have h : rise ξ 0 t = t+ξ.val := by
        simp only [rise,zero_mul,add_zero]
        rw [← ZMod.val_natCast_of_lt (show t+ξ.val < p by unfold t; omega)]
        simp only [Nat.cast_add,ZMod.natCast_zmod_val]
      refine mark_of (by omega) (by omega) (Or.inl rfl) h (by unfold wide t; omega) ?_
      convert hdiv i using 1
      unfold t
      push_cast
      ring
    · exact fun i _ j _ e => Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel e)
  have a := (div_scale hd (by omega : d ≤ m)).trans (Nat.mul_le_mul_left _ many)
  rw [sq]
  exact (Nat.mul_le_mul (by omega : m ≤ 32*p) a).trans (by ring_nf; exact le_rfl)

theorem mark_count (n : ℕ) (z : Pt) (hξ : interior m ξ) (ζ : ZMod p)
    (thin : 100*m ≤ p) (hd : 0 < d) (dm : 2*d ≤ m)
    (big : 1536*p^7*(16*d)^4 ≤ m^8) :
    m^2 ≤ 64*p*d*(marks n m z ξ ζ d).card := by
  by_cases hz : ζ = 0
  · rw [hz]; exact central_count n z hξ hd dm
  · exact outside_count n z ξ hz thin hd dm big

end
end MCap
