import PowScore
/-! Removing a coprime factor while retaining all attainable scores. -/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


variable {c : ℤ} {v : ℕ}

def reduceX (p b : ℕ) (Q : Pt) : Pt := (Q.1 % z p b,Q.2)

lemma forget (hp : p.Prime) (hc : ¬ (p:ℤ) ∣ c) (h : Cap (z p b*c) (z p a) S) :
    Cap (z p b) (z p a) S := by
  intro P hP Q hQ R hR ne nx ny hh
  apply h P hP Q hQ R hR ne nx ny
  simpa only [mul_one] using hh.glue (trivialX c P Q R) (absunit hp hc (a+b))
    (z_dvd p (Nat.le_add_left _ _)) (z_dvd p (Nat.le_add_right _ _)) dvd_rfl (one_dvd _)

lemma reduce_inj (h : Cap (z p b) (z p a) S) (hs : 2 < S.card) :
    Set.InjOn (reduceX p b) ↑S := by
  intro P hP Q hQ e
  by_contra ne
  have he : P.1 ≡ Q.1 [ZMOD z p b] := congrArg Prod.fst e
  have hh : P.2 = Q.2 := by simpa [reduceX] using congrArg Prod.snd e
  have sub : S ⊆ {P,Q} := by
    intro R hR
    by_contra hn
    have pr : P ≠ R := fun e => hn (mem_insert.mpr (Or.inl e.symm))
    have qr : Q ≠ R := fun e => hn (mem_insert.mpr (Or.inr (mem_singleton.mpr e.symm)))
    apply h P hP Q hQ R hR ne pr qr
    refine ⟨R.1-P.1,R.2-P.2,⟨0,?_,?_⟩,1,?_,?_⟩
    · simpa only [mul_zero,sub_self] using he.sub (Int.ModEq.refl P.1)
    · simp [hh,Int.ModEq]
    · simp [Int.ModEq]
    · simp [Int.ModEq]
  exact not_le.mpr hs ((card_le_card sub).trans card_le_two)

lemma score_reduce (hp : p.Prime) (ha : 0 < a)
    (hc : ¬ (p:ℤ) ∣ c) (h : Score p a (z p b*c) v) : Score p a (z p b) v := by
  by_cases hv : v ≤ 2
  · exact two_score hp ha (pos hp _) hv
  obtain ⟨S,hS,h',he⟩ := h
  have hg := forget hp hc (cap_iff.mpr h')
  have hi := reduce_inj hg (by omega)
  refine ⟨S.image (reduceX p b),?_,cap_iff.mp ?_,by rwa [card_image_of_injOn hi]⟩
  · intro Q hQ
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hQ
    exact ⟨Int.emod_nonneg _ (pos hp _).ne',Int.emod_lt_of_pos _ (pos hp _),(hS P hP).2.2⟩
  · intro A hA B hB C hC pq pr qr e
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hA
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hB
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hC
    apply hg P hP Q hQ R hR (fun s => pq (congrArg _ s)) (fun s => pr (congrArg _ s))
      (fun s => qr (congrArg _ s))
    exact line_shift e (zmod _ _) (Int.ModEq.refl _) (zmod _ _) (Int.ModEq.refl _)
      (zmod _ _) (Int.ModEq.refl _)

lemma cut (hp : p.Prime) (ha : 0 < a) {n : ℤ} (hn : 0 < n)
    (hd : z p b ∣ n) (hu : ¬ z p (b+1) ∣ n) :
    Score p a n v ↔ Score p a (z p b) v := by
  constructor
  · obtain ⟨c,rfl⟩ := hd
    apply score_reduce hp ha
    intro e
    rw [z_add1] at hu
    exact hu (mul_dvd_mul_left _ e)
  exact score_lift hn hd

end TorusPower
