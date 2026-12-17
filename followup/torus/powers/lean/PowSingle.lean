import PowSplit
/-! Three different initial digits are ruled out by a Vandermonde product. -/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


variable {x y w : ℤ}

lemma residue_ne (h : x%p ≠ y%p) : ¬ (p:ℤ) ∣ y-x :=
  fun e => h (Int.modEq_iff_dvd.mpr e)

lemma distinct_block (hp : p.Prime) (hxy : x%p ≠ y%p) (hxw : x%p ≠ w%p)
    (hyw : y%p ≠ w%p) : ¬ Three p (a+1) x y w := by
  intro h
  by_cases hh : p = 2
  · subst p
    omega
  have hw : 2 ≤ width p (a+1) := by simp [width,step,hh]; omega
  obtain ⟨u,v,hy,hw',e⟩ := cross_product h
  simp only [row] at hy hw' e
  have hu := hy.of_dvd (p_dvd _ (Nat.succ_pos _))
  have hv := hw'.of_dvd (p_dvd _ (Nat.succ_pos _))
  have he := e.of_dvd (z_dvd p hw)
  have f (z' : ℤ) :
      code p (a+1) z' - code p (a+1) x ≡ p*(z'^2-x^2) [ZMOD (p:ℤ)^2] := by
    rw [mul_sub]
    exact (code_mod a z').sub (code_mod a x)
  have H : (w^2-x^2)*u ≡ (y^2-x^2)*v [ZMOD (p:ℤ)] := by
    apply cancel_scale (Int.ofNat_pos.mpr hp.pos).ne'
    rw [← mul_assoc,← mul_assoc,← sq]
    exact ((f w).symm.mul_right u).trans (he.trans ((f y).mul_right v))
  have he' := ((hu.symm.mul_left (w^2-x^2)).trans H).trans (hv.mul_left (y^2-x^2))
  have hd := Int.modEq_iff_dvd.mp he'.symm
  rw [show (w^2-x^2)*(y-x) - (y^2-x^2)*(w-x) =
    (w-x)*((y-x)*(w-y)) by ring] at hd
  have cp {x : ℤ} (hn : ¬ (p:ℤ) ∣ x) : IsCoprime (p:ℤ) x := by
    simpa only [z,pow_one] using absunit hp hn 1
  exact residue_ne hyw ((cp (residue_ne hxy)).dvd_of_dvd_mul_left
    ((cp (residue_ne hxw)).dvd_of_dvd_mul_left hd))

lemma all_same (hp : p.Prime)
    (hx : x ∈ box p (a+1)) (hy : y ∈ box p (a+1)) (hw : w ∈ box p (a+1))
    (xy : x ≠ y) (xw : x ≠ w) (yw : y ≠ w)
    (h : Three p (a+1) x y w) : x%p = y%p ∧ x%p = w%p := by
  by_cases e : x%p = y%p
  · exact ⟨e,repeat_iff hp hx hy xy e h⟩
  by_cases f : x%p = w%p
  · exact False.elim (e (repeat_iff hp hx hw xw f (Line.swap h)))
  by_cases g : y%p = w%p
  · exact False.elim (e (repeat_iff hp hy hw yw g (Line.swap (Line.flip h))).symm)
  exact False.elim (distinct_block hp e f g h)

lemma descend (hp : p.Prime) (ha : 0 < a)
    (ex : x%p = y%p) (ey : x%p = w%p)
    (h : Three p (a+1) x y w) : Three p a (x/p) (y/p) (w/p) := by
  let u : Pt := (p*symbol p x,x%p)
  have eq (t : ℤ) (ht : x%p = t%p) :
      row p (a+1) t = dilate (z p (step p)) p u (row p a (t/p)) := by
    apply Prod.ext
    · simp only [row,code,dilate,u,symbol,ht]
    · simp only [row,dilate,u,ht,Int.emod_add_ediv]
  unfold Three at h
  rw [eq x rfl,eq y ex,eq w ey,width_add p ha,prod,z_add1,mul_comm (z p a)] at h
  exact pull_back (pos hp _).ne' (Int.ofNat_pos.mpr hp.pos).ne' h

lemma tail_ne (xy : x ≠ y) (h : x%p = y%p) : x/p ≠ y/p := by
  intro e
  have := same_diff h
  rw [e,sub_self,mul_zero] at this
  omega

theorem single (hp : p.Prime) (a : ℕ) (hx : x ∈ box p a)
    (hy : y ∈ box p a) (hw : w ∈ box p a)
    (xy : x ≠ y) (xw : x ≠ w) (yw : y ≠ w) : ¬ Three p a x y w := by
  induction a generalizing x y w with
  | zero =>
    simp [box,z] at hx hy
    omega
  | succ a ih =>
    intro h
    obtain ⟨e,f⟩ := all_same hp hx hy hw xy xw yw h
    by_cases h0 : a=0
    · subst a
      have he : x ≡ y [ZMOD z p (0+1)] := by
        simpa only [Nat.zero_add,z,pow_one] using (show x ≡ y [ZMOD p] from e)
      exact xy (small hx hy he)
    exact ih (trim hp hx) (trim hp hy) (trim hp hw) (tail_ne xy e) (tail_ne xw f)
      (tail_ne yw (e.symm.trans f)) (descend hp (Nat.pos_of_ne_zero h0) e f h)

end TorusPower
