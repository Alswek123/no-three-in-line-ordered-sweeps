import Maximal

/-! An elementary supply of small distinct primes via a central binomial coefficient. -/
namespace MCap
open Finset

def smallPrimes (n : ℕ) := (range (2*n+1)).filter Nat.Prime

lemma binomial_bound {n : ℕ} (hn : 0 < n) :
    n.centralBinom ≤ (2*n)^(smallPrimes n).card := by
  let f (j : ℕ) := j ^ n.centralBinom.factorization j
  have e : (∏ j ∈ smallPrimes n, f j) = ∏ j ∈ range (2*n+1), f j := by
    refine prod_filter_of_ne (fun j _ h => ?_)
    contrapose! h
    simp [f,Nat.factorization_eq_zero_of_non_prime _ h]
  calc
    _ = ∏ j ∈ smallPrimes n, f j := by rw [e]; exact n.prod_pow_factorization_centralBinom.symm
    _ ≤ ∏ _j ∈ smallPrimes n, (2*n) :=
      prod_le_prod' (fun _ _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*n))
    _ = _ := prod_const _

lemma sq_dominated {r : ℕ} (hr : 8 ≤ r) : 2*r^2 ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ 2 r]
    nlinarith

lemma enough_primes {r : ℕ} (hr : 8 ≤ r) : r ≤ (smallPrimes (r^2)).card := by
  have r2 := Nat.le_self_pow (by decide : 2 ≠ 0) r
  by_contra! h
  have c := binomial_bound (by omega : 0 < r^2)
  apply (Nat.not_le_of_gt (Nat.four_pow_lt_mul_centralBinom (r^2) (by omega)))
  calc
    _ ≤ (2*r^2) * (2*r^2)^(smallPrimes (r^2)).card := Nat.mul_le_mul (by omega) c
    _ = (2*r^2)^((smallPrimes (r^2)).card+1) := (pow_succ' _ _).symm
    _ ≤ (2*r^2)^r := Nat.pow_le_pow_right (by omega) h
    _ ≤ (2^r)^r := Nat.pow_le_pow_left (sq_dominated hr) _
    _ = 2^(r^2) := by rw [← pow_mul,sq]
    _ ≤ 4^(r^2) := Nat.pow_le_pow_left (by decide) _

lemma prime_product {y : ℕ} (S : Finset ℕ) (hS : ∀ u ∈ S, Nat.Prime u ∧ u ≤ y) :
    ∃ D : ℕ, 0 < D ∧ D ≤ y^S.card ∧ (3/2:ℝ)^S.card ≤ R D ∧
      ∀ a : ℕ, a.Prime → a ∣ D → a ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,by decide,by simp,by simp [R],fun a ha hd => ?_⟩
    have := ha.two_le
    have := Nat.le_of_dvd (by decide) hd
    omega
  | @insert u S hu ih =>
    obtain ⟨D,dp,db,dr,pr⟩ := ih (fun a ha => hS a (mem_insert_of_mem ha))
    obtain ⟨hp,hy⟩ := hS u (mem_insert_self _ _)
    have nd : ¬u ∣ D := fun div => hu (pr u hp div)
    rw [card_insert_of_not_mem hu,pow_succ,pow_succ']
    refine ⟨D*u,Nat.mul_pos dp hp.pos,Nat.mul_le_mul db hy,
      (mul_le_mul_of_nonneg_left dr (by norm_num : (0:ℝ) ≤ 3/2)).trans (R_step hp dp nd),?_⟩
    intro a ha div
    rcases ha.dvd_mul.mp div with g|g
    · exact mem_insert_of_mem (pr a ha g)
    · have := (Nat.prime_dvd_prime_iff_eq ha hp).mp g
      exact mem_insert.mpr (Or.inl this)

theorem rich_scale {r : ℕ} (hr : 8 ≤ r) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (2*r^2)^r ∧ (3/2:ℝ)^r ≤ R D := by
  obtain ⟨S,hS,sc⟩ := exists_subset_card_eq (enough_primes hr)
  have b (u : ℕ) (hu : u ∈ S) : u.Prime ∧ u ≤ 2*r^2 := by
    obtain ⟨a,b⟩ := mem_filter.mp (hS hu)
    exact ⟨b,Nat.le_of_lt_succ (mem_range.mp a)⟩
  obtain ⟨D,a,c,d,_⟩ := prime_product S b
  rw [sc] at c d
  exact ⟨D,a,c,d⟩

end MCap
