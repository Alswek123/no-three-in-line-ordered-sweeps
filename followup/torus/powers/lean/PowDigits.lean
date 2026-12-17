import PowScale
/-!
A recursive digit map. Its first digit gives a parabola in the
prime field. Use one further digit to distinguish opposite residues.
-/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


def step (p : ℕ) : ℕ := if p = 2 then 2 else 3
def width (p a : ℕ) : ℕ := step p*a-1
def symbol (p : ℕ) (x : ℤ) : ℤ := (x%p)^2 + p*(x%p)
def code (p : ℕ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | a+1, x => p*symbol p x + z p (step p) * code p a (x/p)

lemma size_step (p : ℕ) : 2 ≤ step p := by unfold step; split <;> decide

lemma width_le (p a : ℕ) : a ≤ width p a := by
  unfold width step
  split <;> omega

lemma width_add (p : ℕ) (ha : 0 < a) : width p (a+1) = step p + width p a := by
  unfold width step
  split <;> omega

variable {x y t : ℤ}
lemma trim (hp : p.Prime) (hx : x ∈ box p (a+1)) : x/p ∈ box p a := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hx
  have h0 : 0 < (p:ℤ) := Int.ofNat_pos.mpr hp.pos
  exact mem_Ico.mpr ⟨Int.ediv_nonneg h1 h0.le,
    Int.ediv_lt_of_lt_mul h0 (by rwa [z_add1] at h2)⟩

lemma same_diff (h : x % p = y % p) : y-x = (p:ℤ)*(y/p-x/p) := by
  rw [mul_sub]
  have := Int.emod_add_ediv x p
  have := Int.emod_add_ediv y p
  omega

lemma same_digit (h : x % p = y % p) (a : ℕ) :
    code p (a+1) y-code p (a+1) x =
      z p (step p) * (code p a (y/p)-code p a (x/p)) := by
  simp only [code,symbol,h,add_sub_add_left_eq_sub,mul_sub]

lemma code_zero (p a : ℕ) (x : ℤ) : (p:ℤ) ∣ code p a x := by
  cases a with
  | zero => simp [code]
  | succ a =>
    rw [code]
    exact dvd_add (dvd_mul_right _ _)
      (dvd_mul_of_dvd_left (p_dvd p (by have := size_step p;omega)) _)

lemma code_first (p a : ℕ) (x : ℤ) :
    code p (a+1) x ≡ p*symbol p x [ZMOD z p (step p)] := by
  change (p*symbol p x + z p (step p)*code p a (x/p)) ≡ _ [ZMOD _]
  rw [Int.modEq_iff_dvd,sub_add_cancel_left]
  exact dvd_neg.mpr (dvd_mul_right _ _)

lemma digit_diff (h : x % p ≠ y % p) :
    ¬ (p:ℤ) ∣ y % p - x % p := by
  intro e
  have he := Int.modEq_iff_dvd.mpr e
  exact h ((zmod _ _).symm.trans (he.trans (zmod _ _)))

lemma no_collision (hp : p.Prime) (h : x % p ≠ y % p) (a : ℕ) :
    ¬ z p (step p) ∣ code p (a+1) y-code p (a+1) x := by
  intro e
  have e' := (left_dvd ((code_first p a y).sub (code_first p a x)) dvd_rfl).mp e
  rw [← mul_sub] at e'
  have h1 : z p (step p) = (p:ℤ)*z p (step p-1) := by
    simpa [z] using (zsub p (j:=1) (a:=step p) (by have := size_step p; omega)).symm
  rw [h1] at e'
  have hp' : 0 < (p:ℤ) := Int.ofNat_pos.mpr hp.pos
  have hd := Int.dvd_of_mul_dvd_mul_left hp'.ne' e'
  rw [show symbol p y - symbol p x =
        (y%p-x%p)*(y%p+x%p+p) by unfold symbol;ring] at hd
  have he := (absunit hp (digit_diff h) _).dvd_of_dvd_mul_left hd
  have hy := Int.emod_nonneg y hp'.ne'
  have hx := Int.emod_nonneg x hp'.ne'
  have by' := Int.emod_lt_of_pos y hp'
  have bx := Int.emod_lt_of_pos x hp'
  by_cases ep : p = 2
  · subst p
    norm_num [step,z] at h he
    omega
  · have hg := hp.two_le
    have hn : (3:ℤ) ≤ p := by omega
    have low := Int.le_of_dvd (by omega) he
    have hw : z p (step p-1) = (p:ℤ)^2 := by simp [step,ep,z]
    rw [hw] at low
    nlinarith

end TorusPower
