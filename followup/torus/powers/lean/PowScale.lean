import PowBasic
/-!
Unscaling a triple in a coset of a rectangular subgroup.
The gcd of the two parameters gives a common step inside the subgroup.
-/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


variable {c M N u v x y : ℤ}

lemma cancel_scale (hc : c ≠ 0) (h : c*x ≡ c*y [ZMOD c*M]) :
    x ≡ y [ZMOD M] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  apply Int.dvd_of_mul_dvd_mul_left hc
  rwa [mul_sub]

lemma divisible_gcd {t s : ℤ} (hx : u*t ≡ c*x [ZMOD c*M])
    (hy : u*s ≡ c*y [ZMOD c*M]) : c ∣ u*(Int.gcd t s : ℤ) := by
  have h1 : c ∣ u*t := (left_dvd hx (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  have h2 : c ∣ u*s := (left_dvd hy (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  rw [Int.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

lemma reduce_step {t r g : ℤ} (hc : c ≠ 0) (hu : u*g = c*v)
    (ht : t = g*r) (hx : u*t ≡ c*x [ZMOD c*M]) : v*r ≡ x [ZMOD M] := by
  apply cancel_scale hc
  rw [ht,← mul_assoc,hu,mul_assoc] at hx
  exact hx

def dilate (c d : ℤ) (w s : Pt) : Pt := (w.1+c*s.1,w.2+d*s.2)

lemma pull_back {c d : ℤ} {w : Pt} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : Line (c*M) (d*N) (dilate c d w P) (dilate c d w Q) (dilate c d w R)) :
    Line M N P Q R := by
  obtain ⟨a,b,⟨t,hx,hy⟩,s,kx,ky⟩ := h
  simp only [dilate,add_sub_add_left_eq_sub,← mul_sub] at hx hy kx ky
  obtain ⟨e,he⟩ := divisible_gcd hx kx
  obtain ⟨f,hf⟩ := divisible_gcd hy ky
  obtain ⟨r,hr⟩ := (show (Int.gcd t s : ℤ) ∣ t from Int.gcd_dvd_left)
  obtain ⟨u,hu⟩ := (show (Int.gcd t s : ℤ) ∣ s from Int.gcd_dvd_right)
  exact ⟨e,f,⟨r,reduce_step hc he hr hx,reduce_step hd hf hr hy⟩,
    u,reduce_step hc he hu kx,reduce_step hd hf hu ky⟩

lemma line_shift {P' Q' R' : Pt} (h : Line M N P Q R)
    (p1 : P.1 ≡ P'.1 [ZMOD M]) (p2 : P.2 ≡ P'.2 [ZMOD N])
    (q1 : Q.1 ≡ Q'.1 [ZMOD M]) (q2 : Q.2 ≡ Q'.2 [ZMOD N])
    (r1 : R.1 ≡ R'.1 [ZMOD M]) (r2 : R.2 ≡ R'.2 [ZMOD N]) :
    Line M N P' Q' R' := by
  obtain ⟨a,b,⟨t,hx,hy⟩,s,kx,ky⟩ := h
  exact ⟨a,b,⟨t,hx.trans (q1.sub p1),hy.trans (q2.sub p2)⟩,
    s,kx.trans (r1.sub p1),ky.trans (r2.sub p2)⟩

lemma cross_product (h : Line M N P Q R) :
    ∃ u v : ℤ, u ≡ Q.2-P.2 [ZMOD N] ∧ v ≡ R.2-P.2 [ZMOD N] ∧
      (R.1-P.1)*u ≡ (Q.1-P.1)*v [ZMOD M] := by
  obtain ⟨a,b,⟨t,hx,hy⟩,s,kx,ky⟩ := h
  refine ⟨b*t,b*s,hy,ky,?_⟩
  apply (kx.symm.mul_right _).trans
  rw [show a*s*(b*t) = a*t*(b*s) by ring]
  exact hx.mul_right _

lemma obstruction (hp : p.Prime) {i : ℕ} (hj : j < a) (hi : j+i ≤ b)
    (h : Line (z p b) (z p a) P Q R)
    (hy : z p j ∣ Q.2-P.2) (hn : ¬ z p (j+1) ∣ Q.2-P.2)
    (hx : z p (j+i) ∣ Q.1-P.1) : z p i ∣ R.1-P.1 := by
  obtain ⟨u,v,uy,_,e⟩ := cross_product h
  obtain ⟨w,ew,hw⟩ := exact_factor
    ((left_dvd uy (z_dvd p hj.le)).mpr hy) (mt (left_dvd uy (z_dvd p hj)).mp hn)
  have hu := (left_dvd e (z_dvd p hi)).mpr (dvd_mul_of_dvd_left hx v)
  rw [prod,ew,show (R.1-P.1)*(z p j*w) = z p j*(w*(R.1-P.1)) by ring] at hu
  exact (absunit hp hw i).dvd_of_dvd_mul_left
    (Int.dvd_of_mul_dvd_mul_left (pos hp j).ne' hu)

end TorusPower
