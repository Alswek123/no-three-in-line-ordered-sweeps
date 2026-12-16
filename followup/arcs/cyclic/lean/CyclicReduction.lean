import CyclicSmallPrime

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


/-- The eight finite graph searches, before reference to any implementation. -/
def Core (n : ℕ) : Prop :=
  n = 9 ∨ n = 10 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 21 ∨ n = 24 ∨ n = 33

def CoreFree := ∀ n : ℕ, Core n → ¬ ExistsGraph n

private theorem blocked {p q : ℕ} (test : CoreFree)
    [Fact p.Prime] [Fact q.Prime] (pq : p < q) (q5 : 5 ≤ q) :
    ¬ ExistsGraph (p*q) := by
  by_cases h : 5 ≤ p
  · exact no_product h pq
  by_cases k : 4*p < q+1
  · exact no_long_product pq k
  apply test
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have l : p = 2 ∨ p = 3 := by
    have := hp.two_le
    have := hp.eq_two_or_odd
    omega
  have b : q = 5 ∨ q = 7 ∨ q = 11 := by
    have := hq.eq_two_or_odd
    have : q ≠ 9 := by intro e;rw [e] at hq;exact (by decide : ¬ Nat.Prime 9) hq
    omega
  unfold Core
  rcases l with rfl|rfl <;> omega

theorem prime_factor_small {n : ℕ} (pos : 0 < n) (g : ExistsGraph n)
    (np : ¬n.Prime) (test : CoreFree) (p : ℕ) (hp : p.Prime) (dv : p ∣ n) :
    p = 2 ∨ p = 3 := by
  by_contra c
  have : Fact p.Prime := ⟨hp⟩
  have p5 : 5 ≤ p := by have := hp.two_le; have := hp.eq_two_or_odd;omega
  obtain ⟨k,rfl⟩ := dv
  by_cases hk : k = 1
  · rw [hk,mul_one] at np
    exact np hp
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd hk
  have : Fact q.Prime := ⟨hq⟩
  have t := factor pos g (Nat.mul_dvd_mul_left p dq)
  rcases lt_trichotomy p q with e|e|e
  · exact blocked test e (by omega) t
  · subst q
    exact no_square p5 t
  rw [Nat.mul_comm p q] at t
  exact blocked test e p5 t

theorem reduce_graph {n : ℕ} (pos : 0 < n) (test : CoreFree)
    (g : ExistsGraph n) (np : ¬n.Prime) : Exceptions n := by
  have n9 : ¬ 9 ∣ n := fun d => test 9 (by unfold Core;decide) (factor pos g d)
  have n16 : ¬ 16 ∣ n := fun d => test 16 (by unfold Core;decide) (factor pos g d)
  have n24 : ¬ 24 ∣ n := fun d => test 24 (by unfold Core;decide) (factor pos g d)
  have w (r : ℕ) (h : r ∣ n) : n = r ∨ 2*r ∣ n ∨ 3*r ∣ n := by
    obtain ⟨k,e⟩ := h
    by_cases hk : k = 1
    · left;simpa [hk] using e
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd hk
    have s : p ∣ n := by rw [e];exact dvd_mul_of_dvd_right dp _
    have z : p*r ∣ n := by rw [e,mul_comm p];exact Nat.mul_dvd_mul_left r dp
    rcases prime_factor_small pos g np test p hp s with rfl|rfl
    · exact Or.inr (Or.inl z)
    exact Or.inr (Or.inr z)
  have n3 : n ≠ 3 := by
    intro h
    subst n
    exact np (by decide)
  have b := w 1 (one_dvd _)
  have e2 := w 2
  have e3 := w 3
  have e4 := w 4
  have e6 := w 6
  have e8 := w 8
  have e12 := w 12
  unfold Exceptions
  omega

theorem reduce_zero {n : ℕ} (pos : 0 < n) (test : CoreFree)
    (yes : ZeroCase n) : Exceptions n := by
  by_cases hp : n.Prime
  · have h : Fact n.Prime := ⟨hp⟩
    have := hp.two_le
    by_cases h3 : 3 ≤ n
    · exact False.elim (no_odd_perm h3 yes)
    exact Or.inr (Or.inl (by omega))
  obtain ⟨f,h⟩ := yes
  exact reduce_graph pos test ⟨_,h⟩ hp

theorem prime_graph {n : ℕ} (p : n.Prime) : ExistsGraph n := by
  have : Fact n.Prime := ⟨p⟩
  refine ⟨fun i => i^2,?_⟩
  intro i j k ij ik jk
  have m := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ij.symm) (sub_ne_zero.mpr ik.symm))
    (sub_ne_zero.mpr jk.symm)
  change (j-i)*(k^2-i^2) - (j^2-i^2)*(k-i) ≠ 0
  rw [show (j-i)*(k^2-i^2) - (j^2-i^2)*(k-i) = (j-i)*(k-i)*(k-j) by ring]
  exact m

end CyclicTriples
