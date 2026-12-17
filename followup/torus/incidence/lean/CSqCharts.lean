import CSqProd
import CSqCoef
import CSqSlopes
/-! A weighted family of directions for every square modulus. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

def both (p a : ℕ) : Frame (p^a) (p^a) := (ax p a 0).both (bx p a 0)

lemma both_size (hp : p.Prime) (ha : 0 < a) :
    (both p a).dirs.card = p^a+p^(a-1) := by
  change ((ax p a 0).dirs.disjSum (bx p a 0).dirs).card = _
  rw [card_disjSum,ax_size,bx_zero hp ha]

lemma both_full (h : Agree (p^a) P Q) :
    (both p a).hits P Q = (both p a).dirs := by
  change ((ax p a 0).hits P Q).disjSum ((bx p a 0).hits P Q) = _
  rw [ax_last h,bx_last h]
  rfl

def Bundle.of_pow (hp : p.Prime) (ha : 0 < a) : Bundle (p^a) where
  F := both p a
  Idx := ℕ
  rows := range (a+1)
  rad i := p^i
  coeff := wt p a
  count := by rw [Nat.divisors_prime_pow hp,card_map]
  div := fun _ hi => pow_dvd_pow _ (Nat.le_of_lt_succ (mem_range.mp hi))
  pos := fun _ _ => Nat.pow_pos hp.pos
  nonneg := fun _ _ => wt_nonneg hp _ _
  le := fun _ _ => wt_le _ _ _
  many := by rw [both_size hp ha]; omega
  mass := by rw [both_size hp ha]; exact wt_squares hp ha
  lower := by
    intro P Q
    by_cases h : Agree (p^a) P Q
    · rw [Frame.w,both_full h,both_size hp ha,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,
        ← wt_all p a ha]
      apply sum_le_sum
      intro i _
      split
      · exact le_rfl
      exact wt_nonneg hp a i
    obtain ⟨j,hj,h1,h2⟩ := agree_max h
    rw [both,Frame.add_w]
    exact (wt_part hj h2 hp).trans (both_lower hp 0 hj.le h1)

theorem exists_bundle (n : ℕ) (hn : 0 < n) : Nonempty (Bundle n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | hp p a hp ha => exact ⟨Bundle.of_pow hp ha⟩
  | h0 => omega
  | h1 => exact ⟨Bundle.one⟩
  | h m n h1 h2 hc ih ik =>
    obtain ⟨A⟩ := ih (by omega)
    obtain ⟨B⟩ := ik (by omega)
    exact ⟨A.mul B (by omega) (by omega) hc⟩

end
end TorusCount
