import PowDigits
/-! Distinct digits, repeated digits, and the stronger divisibility in a block. -/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


variable {x y w : ℤ}

lemma strip_digit (hp : p.Prime) (hy : z p (j+1) ∣ y-x) :
    x % p = y % p ∧ z p j ∣ y/p-x/p := by
  have hp' : 0 < (p:ℤ) := Int.ofNat_pos.mpr hp.pos
  have he : x % p = y % p :=
    Int.modEq_iff_dvd.mpr (dvd_trans (p_dvd p (Nat.succ_pos j)) hy)
  rw [same_diff he,z_add1,mul_comm (z p j)] at hy
  exact ⟨he,Int.dvd_of_mul_dvd_mul_left hp'.ne' hy⟩

lemma contraction (hp : p.Prime) (a : ℕ) (hy : z p j ∣ y-x) :
    z p (j+1) ∣ code p a y-code p a x := by
  induction j generalizing a x y with
  | zero =>
    simpa only [z,Nat.zero_add,pow_one] using dvd_sub (code_zero p a y) (code_zero p a x)
  | succ j ih =>
    cases a with
    | zero => simp [code]
    | succ a =>
      obtain ⟨e,hd⟩ := strip_digit hp hy
      rw [same_digit e]
      apply dvd_trans (z_dvd p (show j+1+1 ≤ step p+(j+1) by have := size_step p;omega))
      rw [prod]
      exact mul_dvd_mul_left _ (ih a hd)

lemma extra (hp : p.Prime) (a : ℕ) (hj : 0 < j) (hy : z p j ∣ y-x) :
    z p (j+step p) ∣ code p (a+1) y-code p (a+1) x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨e,hd⟩ := strip_digit hp hy
  rw [same_digit e,Nat.add_comm (i+1),prod]
  exact mul_dvd_mul_left _ (contraction hp a hd)

def row (p a : ℕ) (x : ℤ) : Pt := (code p a x,x)

def Three (p a : ℕ) (x y w : ℤ) : Prop :=
  Line (z p (width p a)) (z p a) (row p a x) (row p a y) (row p a w)

lemma repeat_iff (hp : p.Prime) (hx : x ∈ box p (a+1)) (hy : y ∈ box p (a+1))
    (hne : x ≠ y) (he : x%p = y%p) (h : Three p (a+1) x y w) :
    x%p = w%p := by
  have ne : ¬ z p (a+1) ∣ y-x := fun e => hne (small hx hy (Int.modEq_iff_dvd.mpr e))
  obtain ⟨i,hi,hd,hn⟩ := split_order ne
  have ht : 0 < i := by
    by_contra! e
    rw [show i=0 by omega] at hn
    exact hn (by simpa [z] using (Int.modEq_iff_dvd.mp
      (show x ≡ y [ZMOD p] from he)))
  have ha : i+step p ≤ width p (a+1) := by
    rw [width_add p (by omega)]
    have := width_le p a
    omega
  have dvd := obstruction hp hi ha h hd hn (extra hp a ht hd)
  by_contra he'
  exact no_collision hp he' a dvd

lemma code_mod (a : ℕ) (x : ℤ) :
    code p (a+1) x ≡ (p:ℤ)*x^2 [ZMOD (p:ℤ)^2] := by
  apply ((code_first p a x).of_dvd (z_dvd p (size_step p))).trans
  have e : symbol p x ≡ x^2 [ZMOD p] := by
    have hm := (zmod (p:ℤ) x).mul (zmod _ x)
    rw [← sq,← sq] at hm
    apply Int.ModEq.trans _ hm
    unfold symbol
    rw [Int.modEq_iff_dvd,sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  rw [z,sq (p:ℤ)]
  exact e.mul_left'

end TorusPower
