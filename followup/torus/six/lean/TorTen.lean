import TorNine
/-!
Any two points agree in one of three binary labels. With eleven sites,
each side of each binary partition must have five or more sites.
-/
namespace TorusSix

def Binary (f : Pt → ℤ) : Prop :=
  ∀ p q r : Pt, f q%2 = f p%2 → f r%2 = f p%2 → Line 2 2 p q r

lemma binary_pair (p q : Pt) : ∃ f, Binary f ∧ f p%2 = f q%2 := by
  by_cases h : p.1%2 = q.1%2
  · exact ⟨Prod.fst,fun _ _ _ => vertical 2,h⟩
  by_cases k : p.2%2 = q.2%2
  · exact ⟨Prod.snd,fun _ _ _ => horizontal 2,k⟩
  refine ⟨fun s => s.1+s.2,?_,?_⟩
  · intro a b c ha hb
    refine ⟨1,-1,⟨b.1-a.1,by simp [Int.ModEq],?_⟩,c.1-a.1,by simp [Int.ModEq],?_⟩
    · simp only [neg_mul,one_mul]
      exact Int.modEq_iff_dvd.mpr (by
        convert Int.modEq_iff_dvd.mp
          (show a.1+a.2 ≡ b.1+b.2 [ZMOD 2] from ha.symm) using 1
        ring)
    · simp only [neg_mul,one_mul]
      exact Int.modEq_iff_dvd.mpr (by
        convert Int.modEq_iff_dvd.mp
          (show a.1+a.2 ≡ c.1+c.2 [ZMOD 2] from hb.symm) using 1
        ring)
  · rw [Int.add_emod p.1,Int.add_emod q.1]
    have e : p.1%2 + q.1%2 = 1 := by omega
    have d : p.2%2 + q.2%2 = 1 := by omega
    rw [show q.1%2 + q.2%2 = 2 - (p.1%2+p.2%2) by omega]
    omega

variable {S : Board} {m : ℤ}

lemma cap_slice (h : Cap 6 (18*m) S) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m)
    {f : Pt → ℤ} (hf : Binary f) (i : ℤ) : Cap 3 9 (slice S f 2 i) := by
  intro p hp q hq r hr pq pr qr hl
  simp only [mem_slice] at hp hq hr
  have e := hf p q r (hq.2.trans hp.2.symm) (hr.2.trans hp.2.symm)
  have h18 : IsCoprime 18 m := (cop6 h2 h3).mul_left (cop3 h3)
  have u : Line 6 18 p q r :=
    e.glue hl (cop2 (m:=9) (by decide)) dvd_rfl dvd_rfl (by decide) dvd_rfl
  exact h p hp.1 q hq.1 r hr.1 pq pr qr (by
    simpa using u.glue (trivialY m p q r) h18 (by decide) dvd_rfl (one_dvd _) dvd_rfl)

lemma upper_ten (h : Cap 6 (18*m) S) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) :
    S.card ≤ 10 := by
  by_contra! hc
  have small : S.card ≤ 9 := by
    apply sum_three (f:=Prod.snd) (v:=3)
    intro i
    apply sum_three (f:=Prod.fst) (v:=1)
    intro j
    by_contra! hz
    obtain ⟨p,q,hp,hq,ne⟩ := Finset.one_lt_card_iff.mp hz
    simp only [mem_slice] at hp hq
    obtain ⟨f,hf,e⟩ := binary_pair p q
    have ha := cap_slice h h2 h3 hf
    have h0 := (ha 0).pencils.six
    have h1 := (ha 1).pencils.six
    have hd := slices_two S f
    have hg : 5 ≤ (slice S f 2 (f p%2)).card := by
      rcases (show f p%2 = 0 ∨ f p%2 = 1 by omega) with he|he <;> rw [he] <;> omega
    exact ne ((ha _).separate hg (mem_slice.mpr ⟨hp.1.1,rfl⟩)
      (mem_slice.mpr ⟨hq.1.1,e.symm⟩) (hp.2.trans hq.2.symm) (hp.1.2.trans hq.1.2.symm))
  omega

end TorusSix
