import MaxSmooth

namespace MCap
open Finset
noncomputable section

variable {p m d : ℕ}

lemma div_scale (hd : 0 < d) (hm : d ≤ m) : m ≤ 2*d*(m/d) := by
  have h₁ := Nat.div_add_mod m d
  have h₂ := Nat.mod_lt m hd
  have h₃ := Nat.mul_le_mul_left d ((Nat.le_div_iff_mul_le hd).mpr
    (show 1*d ≤ m by simpa))
  rw [Nat.mul_one] at h₃
  rw [mul_assoc]
  omega

lemma step_lt {j : ℕ} (hj : j < m/d) : d*j+d ≤ m := by
  rw [← Nat.mul_succ]
  exact (Nat.mul_le_mul_left d (show j+1 ≤ m/d from hj)).trans (Nat.mul_div_le _ _)

lemma small_step {j : ℕ} (hd : 0 < d) (hj : j < m/(2*d)) : 2*(d*j) < m := by
  have := step_lt hj
  rw [mul_assoc] at this
  omega

def rect (p m d : ℕ) : Finset (Plane p) :=
  (range (m/2) ×ˢ range (m/(2*d))).image
    (fun i => ((i.1:ZMod p), ((d*i.2:ℕ):ZMod p)))

lemma rect_spec (hd : 0 < d) {u : Plane p} (hu : u ∈ rect p m d) :
    ∃ i j : ℕ, 2*i < m ∧ 2*(d*j) < m ∧ u = ((i:ZMod p),((d*j:ℕ):ZMod p)) := by
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hu
  simp only [mem_product,mem_range] at h
  exact ⟨i,j,by omega,small_step hd h.2,rfl⟩

lemma rect_lower (hd : 0 < d) (dm : 2*d ≤ m) (mp : m ≤ p) :
    m^2 ≤ 16*d*(rect p m d).card := by
  unfold rect
  rw [card_image_of_injOn,card_product,card_range,card_range]
  · have h := Nat.mul_le_mul (div_scale (by decide : 0<2) (by omega : 2≤m))
      (div_scale (by omega : 0<2*d) dm)
    rw [sq]
    exact h.trans (by ring_nf; exact le_rfl)
  · rintro ⟨i,j⟩ a ⟨r,s⟩ b e
    simp only [mem_coe,mem_product,mem_range] at a b
    have u := small_step hd a.2
    have v := small_step hd b.2
    exact Prod.ext (cast_inj (by change i < p; omega) (by change r < p; omega) (Prod.mk.inj e).1)
      (Nat.eq_of_mul_eq_mul_left hd (cast_inj (by change d*j < p; omega)
        (by change d*s < p; omega) (Prod.mk.inj e).2))

lemma rect_large (hd : 0 < d) (dm : 2*d ≤ m) (mp : m ≤ p)
    (big : 1536*p^7*(16*d)^4 ≤ m^8) : 1536*p^7 ≤ (rect p m d).card^4 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (16*d)^4 by positivity)
  refine big.trans ?_
  rw [mul_comm _ ((16*d)^4)]
  rw [show m^8 = (m^2)^4 by ring,← mul_pow]
  exact Nat.pow_le_pow_left (rect_lower hd dm mp) _

lemma adjust (hd : 0 < d) (a : ℤ) :
    ∃ δ : ℕ, δ < d ∧ ∀ j : ℕ, (d:ℤ) ∣ a + δ + d * (j:ℤ) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let r : ZMod d := -a
  refine ⟨r.val,r.val_lt,fun j => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    ZMod.natCast_self,zero_mul,add_zero]
  exact add_neg_cancel _

end
end MCap
