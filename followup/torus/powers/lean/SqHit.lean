import SqCost
/-! Terminal directions on the 4 by 2 exponent torus. -/
namespace TorusPower
open TorusSix Finset
namespace Square
variable {p : ℕ} {P Q R A B : Pt} {S T : Board} {s t : ℤ}


def Hit (p n : ℕ) (t : ℤ) (P Q : Pt) : Prop :=
  z p 2*t*(Q.2-P.2) ≡ Q.1-P.1 [ZMOD z p n]

variable {j : ℕ}

lemma Hit.symm (e : Hit p j t P Q) : Hit p j t Q P := by
  unfold Hit at *
  simpa only [← mul_neg,neg_sub] using e.neg

lemma Hit.trans (u : Hit p j t P Q) (v : Hit p j t Q R) : Hit p j t P R := by
  unfold Hit at *
  simpa only [← mul_add,sub_add_sub_cancel] using v.add u

lemma Hit.red (h : Hit p 4 t P Q) : Hit p 3 t P Q :=
  Int.ModEq.of_dvd (z_dvd p (show 3 ≤ 4 by decide)) h

lemma Hit.weaken (h : Hit p 3 t P Q) (d : (p:ℤ) ∣ s-t) : Hit p 3 s P Q := by
  apply Int.ModEq.trans _ h
  have he : t ≡ s [ZMOD z p 1] := by
    simpa only [z,pow_one] using Int.modEq_iff_dvd.mpr d
  have e := (Int.ModEq.mul_left' (c:=z p 2) he.symm).mul_right (Q.2-P.2)
  rw [← prod] at e
  exact e

lemma Hit.exact_move (h : Hit p 4 t P Q) (d : (p:ℤ) ∣ s-t)
    (e : (p:ℤ) ∣ Q.2-P.2) : Hit p 4 s P Q := by
  apply Int.ModEq.trans _ h
  rw [Int.modEq_iff_dvd,← sub_mul,← mul_sub,mul_assoc]
  have he : (p:ℤ) ∣ t-s := by simpa using dvd_neg.mpr d
  exact dvd_trans (show z p 4 ∣ z p 2*((p:ℤ)*p) by
    rw [← sq];exact (prod p 2 2).dvd) (mul_dvd_mul_left _ (mul_dvd_mul he e))

lemma Hit.x2 (h : Hit p 3 t P Q) : z p 2 ∣ Q.1-P.1 :=
  (left_dvd h (z_dvd p (show 2 ≤ 3 by decide))).mp
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

lemma Hit.x3 (h : Hit p 3 t P Q) (hy : (p:ℤ) ∣ Q.2-P.2) : z p 3 ∣ Q.1-P.1 := by
  apply (left_dvd h dvd_rfl).mp
  rw [show z p 3 = z p 2 * p from z_add1 p 2,mul_assoc]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hy _)

lemma cell_hit (e : Q ∈ cell S p P) (t : ℤ) : Hit p 3 t P Q := by
  obtain ⟨he,hx⟩ := cmem.mp e
  have hy := (bmem.mp he).2
  rw [Hit,Int.modEq_iff_dvd]
  apply dvd_sub hx
  rw [show z p 3 = z p 2 * p from z_add1 p 2,mul_assoc]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hy _)

lemma shares_far : Shares p (z p 2*t) 1 P Q ↔ Hit p 4 t P Q := by
  constructor
  · rintro ⟨w,hx,hy⟩
    rw [one_mul] at hy
    have ev := (hy.symm.mul_left t).mul_left' (c:=z p 2)
    rw [← prod,← mul_assoc,← mul_assoc] at ev
    exact ev.trans hx
  · intro h
    exact ⟨Q.2-P.2,h,by rw [one_mul]⟩

lemma unique_hit (hp : p.Prime) (hn : ¬ (p:ℤ) ∣ Q.2-P.2)
    (e : Hit p 4 s P Q) (f : Hit p 4 t P Q) (hs : s ∈ box p 2) (ht : t ∈ box p 2) :
    s = t := by
  have h := Int.modEq_iff_dvd.mp ((show _ ≡ _ [ZMOD _] from e).trans (Int.ModEq.symm f))
  rw [← sub_mul,← mul_sub,mul_assoc,show z p 4 = z p 2*z p 2 from prod p 2 2] at h
  have hd := Int.dvd_of_mul_dvd_mul_left (pos hp _).ne' h
  apply small hs ht
  exact Int.modEq_iff_dvd.mpr
    ((absunit hp hn _).dvd_of_dvd_mul_left (by rw [mul_comm];exact hd))

lemma hit_residue (hp : p.Prime) (hn : ¬ (p:ℤ) ∣ Q.2-P.2)
    (e : Hit p 4 s P Q) (f : Hit p 3 t P Q) : (p:ℤ) ∣ s-t := by
  have hh := Int.ModEq.trans f (Int.ModEq.symm e.red)
  have h := Int.modEq_iff_dvd.mp hh
  rw [← sub_mul,← mul_sub,mul_assoc,show z p 3 = z p 2*p from z_add1 _ _] at h
  have hd := Int.dvd_of_mul_dvd_mul_left (pos hp _).ne' h
  have hc : IsCoprime (p:ℤ) (Q.2-P.2) := by simpa [z] using absunit hp hn 1
  exact hc.dvd_of_dvd_mul_left (by rw [mul_comm]; exact hd)

lemma far_exist (hp : p.Prime) (h : z p 2 ∣ Q.1-P.1)
    (hy : ¬ (p:ℤ) ∣ Q.2-P.2) : ∃ t ∈ box p 2, Hit p 4 t P Q := by
  obtain ⟨v,ex⟩ := h
  obtain ⟨t,ht,eq⟩ := invert hp hy 2 v
  refine ⟨t,ht,?_⟩
  rw [Hit,ex,mul_assoc]
  have e := Int.ModEq.mul_left' (c:=z p 2) eq
  rw [← prod] at e
  exact e

end Square
end TorusPower
