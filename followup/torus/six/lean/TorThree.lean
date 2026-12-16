import TorTernary
import TorSimple
/-! The single factor of three case. This gives the conjectured family. -/
namespace TorusSix
variable {p q r : Pt} {m n : ℤ} {S : Board}

lemma Cap.pencils (h : Cap 3 n S) : Pencils S Prod.fst Prod.snd := by
  intro a i
  apply (h.sub (slice_sub _ _ _ _)).bound
  intro p hp q hq r hr
  have e := (mem_slice.mp hp).2
  exact ⟨a,1,⟨q.2-p.2,slope_step ((mem_slice.mp hq).2.trans e.symm),by simp [Int.ModEq]⟩,
    r.2-p.2,slope_step ((mem_slice.mp hr).2.trans e.symm),by simp [Int.ModEq]⟩

lemma horizontal (n : ℤ) (h : q.2%m = p.2%m) (k : r.2%m = p.2%m) :
    Line n m p q r := by
  refine ⟨1,0,⟨q.1-p.1,?_,?_⟩,r.1-p.1,?_,?_⟩
  · simp [Int.ModEq]
  · simpa only [zero_mul,sub_self] using
      (show p.2 ≡ q.2 [ZMOD m] from h.symm).sub (Int.ModEq.refl p.2)
  · simp [Int.ModEq]
  · simpa only [zero_mul,sub_self] using
      (show p.2 ≡ r.2 [ZMOD m] from k.symm).sub (Int.ModEq.refl p.2)

lemma Cap.four (h : Cap 3 3 S) : S.card ≤ 4 := by
  apply planar_four h.pencils
  intro i
  apply (h.sub (slice_sub _ _ _ _)).bound
  intro p hp q hq r hr
  have e := (mem_slice.mp hp).2
  exact horizontal 3 ((mem_slice.mp hq).2.trans e.symm) ((mem_slice.mp hr).2.trans e.symm)

lemma upper_eight (h : Cap 6 (3*m) S) (hm : ¬ 3 ∣ m) : S.card ≤ 8 := by
  apply sum_two (f:=Prod.fst) (v:=4)
  intro i
  apply Cap.four
  intro p hp q hq r hr pq pr qr hl
  simp only [mem_slice] at hp hq hr
  have hv := vertical m (hq.2.trans hp.2.symm) (hr.2.trans hp.2.symm)
  have hc := (cop3 (m:=2) (by decide)).mul_right (cop3 hm)
  exact h p hp.1 q hq.1 r hr.1 pq pr qr (hl.glue hv hc dvd_rfl dvd_rfl
    (dvd_mul_right 2 m) (dvd_mul_left m 2))

lemma upper_odd_three (h : Cap 6 (3*m) S) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) :
    S.card ≤ 4 := by
  apply Cap.four
  intro p hp q hq r hr pq pr qr hl
  have hv : Line 2 m p q r := by
    simpa using (trivialX 2 p q r).glue (trivialY m p q r) (cop2 h2)
      dvd_rfl (one_dvd _) (one_dvd _) dvd_rfl
  have hc := (cop3 (m:=2) (by decide)).mul_right (cop3 h3)
  exact h p hp q hq r hr pq pr qr (hl.glue hv hc dvd_rfl dvd_rfl
    (dvd_mul_right 2 m) (dvd_mul_left m 2))

end TorusSix
