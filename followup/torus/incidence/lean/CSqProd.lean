import CSqBase
/-! Multiplying two profiles at coprime moduli. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

lemma divprod (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    m.divisors.card * n.divisors.card ≤ (m*n).divisors.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun t : ℕ × ℕ => t.1*t.2)
  · intro t ht
    obtain ⟨a,b⟩ := mem_product.mp ht
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp a).1
      (Nat.mem_divisors.mp b).1,(Nat.mul_pos hm hn).ne'⟩
  · rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw he
    obtain ⟨h1,h2⟩ := mem_product.mp hxy
    obtain ⟨h3,h4⟩ := mem_product.mp hzw
    change x*y=z*w at he
    have xw := (hc.of_dvd_left (Nat.mem_divisors.mp h1).1).of_dvd_right (Nat.mem_divisors.mp h4).1
    have zy := (hc.of_dvd_left (Nat.mem_divisors.mp h3).1).of_dvd_right (Nat.mem_divisors.mp h2).1
    have hx : x = z := dvd_antisymm (xw.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ y : x ∣ z*w))
      (zy.dvd_of_dvd_mul_right (by rw [he];exact dvd_mul_right _ _))
    have hy : y = w := dvd_antisymm (zy.symm.dvd_of_dvd_mul_left (by rw [← he];exact dvd_mul_left _ _))
      (xw.symm.dvd_of_dvd_mul_left (by rw [he];exact dvd_mul_left _ _))
    exact Prod.ext hx hy

def Bundle.one : Bundle 1 where
  F := {
    Idx := Unit
    dirs := {()}
    hits := fun _ _ => {()}
    sub := fun _ _ => Subset.rfl
    joined := fun P Q R _ _ _ => by simpa using trivialX 1 P Q R }
  Idx := Unit
  rows := {()}
  rad := fun _ => 1
  coeff := fun _ => 1
  count := by simp
  div := by simp
  pos := by simp
  nonneg := by simp
  le := by simp
  many := by simp
  mass := by simp
  lower := by simp [Agree,Frame.w]

def Bundle.mul (A : Bundle m) (B : Bundle n) (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) : Bundle (m*n) where
  F := A.F.cross B.F hc dvd_rfl
  Idx := A.Idx × B.Idx
  rows := A.rows ×ˢ B.rows
  rad i := A.rad i.1 * B.rad i.2
  coeff i := A.coeff i.1 * B.coeff i.2
  count := by
    rw [card_product]
    exact (Nat.mul_le_mul A.count B.count).trans (divprod hm hn hc)
  div := by
    intro i hi
    obtain ⟨x,y⟩ := mem_product.mp hi
    exact Nat.mul_dvd_mul (A.div _ x) (B.div _ y)
  pos := by
    intro i hi
    obtain ⟨x,y⟩ := mem_product.mp hi
    exact Nat.mul_pos (A.pos _ x) (B.pos _ y)
  nonneg := by
    intro i hi
    obtain ⟨x,y⟩ := mem_product.mp hi
    exact mul_nonneg (A.nonneg _ x) (B.nonneg _ y)
  le := by
    intro i hi
    obtain ⟨x,y⟩ := mem_product.mp hi
    rw [Nat.cast_mul]
    exact mul_le_mul (A.le _ x) (B.le _ y) (B.nonneg _ y) (Nat.cast_nonneg _)
  many := by
    simp only [Frame.cross,card_product]
    exact Nat.mul_le_mul A.many B.many
  mass := by
    simp only [Frame.cross,card_product,Nat.cast_mul,A.mass,B.mass,sum_product,mul_pow,mul_div_mul_comm]
    rw [mul_mul_mul_comm,Finset.sum_mul]
    simp only [Finset.mul_sum]
  lower := by
    intro P Q
    rw [Frame.cross_w]
    refine le_trans ?_ (mul_le_mul (A.lower P Q) (B.lower P Q)
      (sum_nonneg fun i hi => ite_nonneg (B.nonneg i hi) le_rfl)
      (by unfold Frame.w; positivity))
    rw [sum_product,Finset.sum_mul]
    exact le_of_eq (sum_congr rfl fun x hx => by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [agree_prod hc (A.div x hx) (B.div y hy)]
      split_ifs <;> simp_all)

end
end TorusCount
