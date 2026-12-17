import CSqBase
/-! An elementary divisor bound with an arbitrary positive integer exponent. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

def smallPrimes (k n : ℕ) := n.primeFactors.filter (fun p => p < 2^k)

lemma small_bound (k n : ℕ) : (smallPrimes k n).card ≤ 2^k := by
  have sub : smallPrimes k n ⊆ range (2^k) :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  simpa using card_le_card sub

lemma small_prod (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (k : ℕ) :
    (smallPrimes k (m*n)).card = (smallPrimes k m).card + (smallPrimes k n).card := by
  have he : Disjoint (smallPrimes k m) (smallPrimes k n) :=
    hc.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint he,smallPrimes,Nat.primeFactors_mul hm.ne' hn.ne',filter_union]
  rfl

lemma cards_mul (hm : 0 < m) (hn : 0 < n) :
    (m*n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  have sub : (m*n).divisors ⊆ (m.divisors ×ˢ n.divisors).image (fun e => e.1*e.2) := by
    intro d hd
    obtain ⟨u,v,x,y,h⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨x,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨y,hn.ne'⟩⟩,h⟩
  rw [← card_product]
  exact (card_le_card sub).trans card_image_le

lemma succ_pow (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

lemma small_cost (hk : 0 < k) (a : ℕ) :
    (a+1)^k ≤ (k^k)*2^a := by
  have hs := Nat.mod_add_div a k
  have ht := Nat.mod_lt a hk
  have he : a+1 ≤ k*(a/k+1) := by rw [mul_add,mul_one]; omega
  have hg : a+1 ≤ k*2^(a/k) := he.trans (Nat.mul_le_mul_left k (succ_pow _))
  apply (Nat.pow_le_pow_left hg k).trans
  rw [mul_pow,← pow_mul,Nat.mul_comm (a/k)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le a k))

def overhead (k n : ℕ) : ℕ := (k^k)^(smallPrimes k n).card

lemma divisor_aux (hk : 0 < k) (n : ℕ) :
    n.divisors.card^k ≤ overhead k n*n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | h0 => simp [hk.ne']
  | h1 =>
    have h : 0 < overhead k 1 := pow_pos (pow_pos hk _) _
    simpa using h
  | hp p a hp ha =>
    rw [Nat.divisors_prime_pow hp,card_map,card_range]
    unfold overhead smallPrimes
    rw [Nat.primeFactors_prime_pow ha.ne' hp]
    by_cases h : p < 2^k
    · simp only [filter_singleton,h,if_true,card_singleton,pow_one]
      exact (small_cost hk a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _))
    · simp only [filter_singleton,h,if_false,card_empty,pow_zero,one_mul]
      refine (Nat.pow_le_pow_left (succ_pow a) k).trans ?_
      rw [← pow_mul,Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (le_of_not_gt h) _
  | h m n h1 h2 hc u v =>
    have hm : 0 < m := by omega
    have hn : 0 < n := by omega
    apply (Nat.pow_le_pow_left (cards_mul hm hn) k).trans
    rw [mul_pow]
    refine (Nat.mul_le_mul u v).trans ?_
    unfold overhead
    rw [small_prod hm hn hc,pow_add,mul_mul_mul_comm]

theorem divisor_bound (hk : 0 < k) (n : ℕ) :
    n.divisors.card^k ≤ (k^k)^(2^k) * n := by
  exact (divisor_aux hk n).trans (Nat.mul_le_mul_right n
    (Nat.pow_le_pow_right (pow_pos hk _) (small_bound k n)))

end
end TorusCount
