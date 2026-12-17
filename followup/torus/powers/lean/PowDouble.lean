import PowSingle

/-! Two translates of the digit graph. -/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


def raw (p a : ℕ) (u : Pt) : Pt := (u.1+code p a u.2,u.2)
def domain (p a : ℕ) : Board := Ico 0 2 ×ˢ box p a

lemma bit (hp : p.Prime) (h : P ∈ domain p a) : P.1 ∈ Ico (0:ℤ) p := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_product.mp h).1
  have := hp.two_le
  exact mem_Ico.mpr ⟨lo,by omega⟩

lemma raw_bit (p a : ℕ) (P : Pt) : P.1 ≡ (raw p a P).1 [ZMOD p] := by
  rw [Int.modEq_iff_dvd]
  simpa [raw] using code_zero p a P.2

lemma match_bit (hp : p.Prime) (hP : P ∈ domain p a) (hR : R ∈ domain p a)
    (h : (p:ℤ) ∣ (raw p a R).1-(raw p a P).1) : P.1 = R.1 := by
  apply small (bit hp hP) (bit hp hR)
  exact ((raw_bit p a P).trans (Int.modEq_iff_dvd.mpr h)).trans (raw_bit p a R).symm

lemma same_bit (hp : p.Prime) (hP : P ∈ domain p a) (hQ : Q ∈ domain p a)
    (hR : R ∈ domain p a) (ne : P ≠ Q) (e : P.1 = Q.1)
    (hl : Line (z p (width p a)) (z p a) (raw p a P) (raw p a Q) (raw p a R)) :
    P.1 = R.1 := by
  have hx := (mem_product.mp hP).2
  have hy := (mem_product.mp hQ).2
  have he : ¬ z p a ∣ Q.2 - P.2 :=
    fun hd => ne (Prod.ext e (small hx hy (Int.modEq_iff_dvd.mpr hd)))
  obtain ⟨j,hj,hd,hn⟩ := split_order he
  apply match_bit hp hP hR
  have hu : z p (j+1) ∣ (raw p a Q).1-(raw p a P).1 := by
    simpa only [raw,e,add_sub_add_left_eq_sub] using contraction hp a hd
  simpa only [z,pow_one] using obstruction hp hj (le_trans hj (width_le p a)) hl hd hn hu

lemma agree (hp : p.Prime)
    (hP : P ∈ domain p a) (hQ : Q ∈ domain p a) (hR : R ∈ domain p a)
    (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R)
    (hl : Line (z p (width p a)) (z p a) (raw p a P) (raw p a Q) (raw p a R)) :
    P.1 = Q.1 ∧ P.1 = R.1 := by
  by_cases e : P.1 = Q.1
  · exact ⟨e,same_bit hp hP hQ hR pq e hl⟩
  by_cases f : P.1 = R.1
  · exact ⟨same_bit hp hP hR hQ pr f hl.swap,f⟩
  obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_product.mp hP).1
  obtain ⟨lo',hi'⟩ := mem_Ico.mp (mem_product.mp hQ).1
  obtain ⟨lo'',hi''⟩ := mem_Ico.mp (mem_product.mp hR).1
  have he : Q.1 = R.1 := by omega
  exact False.elim (e (same_bit hp hQ hR hP qr he hl.flip.swap).symm)

lemma double_cap (hp : p.Prime)
    (hP : P ∈ domain p a) (hQ : Q ∈ domain p a) (hR : R ∈ domain p a)
    (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R) :
    ¬ Line (z p (width p a)) (z p a) (raw p a P) (raw p a Q) (raw p a R) := by
  intro h
  obtain ⟨hx,hy⟩ := agree hp hP hQ hR pq pr qr h
  apply single hp a (mem_product.mp hP).2 (mem_product.mp hQ).2 (mem_product.mp hR).2
    (fun e => pq (Prod.ext hx e)) (fun e => pr (Prod.ext hy e))
    (fun e => qr (Prod.ext (hx.symm.trans hy) e))
  simpa only [Three,Line,On,row,raw,← hx,← hy,add_sub_add_left_eq_sub] using h

end TorusPower
