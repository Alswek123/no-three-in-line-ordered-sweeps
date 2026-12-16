import TorCounts
namespace TorusSix
variable {p q r : Pt} {m n : ℤ} {S : Board}

lemma vertical (n : ℤ) (h : q.1%m = p.1%m) (k : r.1%m = p.1%m) :
    Line m n p q r := by
  refine ⟨0,1,⟨q.2-p.2,?_,?_⟩,r.2-p.2,?_,?_⟩
  · simpa only [zero_mul,sub_self] using
      (show p.1 ≡ q.1 [ZMOD m] from h.symm).sub (Int.ModEq.refl p.1)
  · simp [Int.ModEq]
  · simpa only [zero_mul,sub_self] using
      (show p.1 ≡ r.1 [ZMOD m] from k.symm).sub (Int.ModEq.refl p.1)
  · simp [Int.ModEq]

lemma upper_two (h : Cap 6 n S) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) : S.card ≤ 2 := by
  apply h.bound
  intro p _ q _ r _
  simpa using (trivialX 6 p q r).glue (trivialY n p q r)
    (cop6 h2 h3) dvd_rfl (one_dvd _) (one_dvd _) dvd_rfl

lemma upper_odd (h : Cap 6 n S) (h2 : ¬ 2 ∣ n) : S.card ≤ 6 := by
  apply sum_three (f:=Prod.fst) (v:=2)
  intro i
  apply (h.sub (slice_sub _ _ _ _)).bound
  intro p hp q hq r hr
  have e := (mem_slice.mp hp).2
  have hv := vertical n ((mem_slice.mp hq).2.trans e.symm) ((mem_slice.mp hr).2.trans e.symm)
  have hc := (cop2 (m:=3) (by decide)).mul_right (cop2 h2)
  simpa using (trivialX 2 p q r).glue hv hc dvd_rfl (one_dvd _)
    (dvd_mul_right 3 n) (dvd_mul_left n 3)

lemma upper_third (h : Cap 6 n S) (h3 : ¬ 3 ∣ n) : S.card ≤ 4 := by
  apply sum_two (f:=Prod.fst) (v:=2)
  intro i
  apply (h.sub (slice_sub _ _ _ _)).bound
  intro p hp q hq r hr
  have e := (mem_slice.mp hp).2
  have hv := vertical n ((mem_slice.mp hq).2.trans e.symm) ((mem_slice.mp hr).2.trans e.symm)
  have hc := (cop3 (m:=2) (by decide)).mul_right (cop3 h3)
  simpa using (trivialX 3 p q r).glue hv hc dvd_rfl (one_dvd _)
    (dvd_mul_right 2 n) (dvd_mul_left n 2)

lemma upper_twelve (h : Cap 6 n S) : S.card ≤ 12 := by
  apply sum_two (f:=Prod.fst) (v:=6)
  intro i
  apply sum_three (f:=Prod.fst) (v:=2)
  intro j
  apply ((h.sub (slice_sub _ _ _ _)).sub (slice_sub _ _ _ _)).bound
  intro p hp q hq r hr
  have hv : ∀ s ∈ slice (slice S Prod.fst 2 i) Prod.fst 3 j, p.1 ≡ s.1 [ZMOD 6] := by
    intro s hs
    simp only [mem_slice] at hp hs
    exact Int.modEq_iff_dvd.mpr ((cop2 (m:=3) (by decide)).mul_dvd
      (Int.modEq_iff_dvd.mp
        (show p.1 ≡ s.1 [ZMOD 2] from hp.1.2.trans hs.1.2.symm))
      (Int.modEq_iff_dvd.mp (show p.1 ≡ s.1 [ZMOD 3] from hp.2.trans hs.2.symm)))
  exact vertical n (hv q hq).symm (hv r hr).symm

end TorusSix
