import AreaTwo
import AreaThree
import AreaTwelve
import AreaTwenty
import AreaSquare

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

open Remainder

theorem double_odd (hq : q.Prime) (h : 3 ≤ q) : Limit (2*q) (2*q+2) := by
  letI : Fact q.Prime := ⟨hq⟩
  intro I _ P a
  have co := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  let f : I → ZMod 2 := fun i => (red 2 P i).1
  have h1 (x : ZMod 2) : (fiber f x).card ≤ q+1 := by
    have e := slice_bound (a.separated co) (by rw [ZMod.card];exact hq.odd_of_ne_two (by omega))
      (none,x)
    rw [ZMod.card] at e
    have sub : fiber f x ⊆ affThrough (red 2 P) (none,x) :=
      fun i hi => mem_aff.mpr ((mem_fiber (f:=f) (i:=i)).mp hi)
    exact (card_le_card sub).trans e
  have e := uniform f h1
  rw [ZMod.card] at e
  omega

def tiny (n : ℕ) := n=4 ∨ n=6 ∨ n=10

theorem first_pair (hp : p.Prime) (hq : q.Prime) (pq : p ≤ q)
    (d : ¬tiny (p*q)) : Limit (p*q) (p*q) := by
  intro J _ X HX
  have p2 := hp.two_le
  have q2 := hq.two_le
  have u := hp.eq_two_or_odd
  have w := hq.eq_two_or_odd
  rcases Classical.em (p = 2) with e|e
  · subst p
    unfold tiny at d
    exact two_product hq (by omega) X HX
  rcases Classical.em (p = q) with g|g
  · subst q
    exact odd_square hp (by omega) X HX
  rcases Classical.em (p = 3) with b|b
  · subst p
    exact three_product hq (by omega) X HX
  exact Limit.weaken (large_pair hp hq (by omega) (by omega)) (Nat.sub_le _ _) X HX

theorem good_pair (hp : p.Prime) (hq : q.Prime) (d : ¬tiny (p*q)) : Limit (p*q) (p*q) := by
  rcases le_total p q with e|e
  · exact first_pair hp hq e d
  rw [Nat.mul_comm] at d ⊢
  exact first_pair hq hp e d

theorem triple (hp : p.Prime) (h : tiny m) : Limit (m*p) (m*p) := by
  intro J _ X HX
  have e := hp.two_le
  have k := hp.eq_two_or_odd
  rcases h with rfl|rfl|rfl
  · rcases Classical.em (p=2) with h2|h2
    · subst p;exact eight X HX
    rcases Classical.em (p=3) with h3|h3
    · subst p;exact twelve X HX
    rcases Classical.em (p=5) with h5|h5
    · subst p;exact twenty X HX
    exact descent (by omega) (show 2*p ∣ 4*p from Nat.mul_dvd_mul_right (by decide) p)
      (two_product hp (by omega)) X HX
  · rcases Classical.em (p=2) with h2|h2
    · subst p;exact twelve X HX
    rcases Classical.em (p=3) with h3|h3
    · subst p;exact descent (by decide) (show 3*3 ∣ 6*3 by decide) (odd_square (by decide) (by decide)) X HX
    exact descent (by omega) (show 3*p ∣ 6*p from Nat.mul_dvd_mul_right (by decide) p)
      (three_product hp (by omega)) X HX
  · rcases Classical.em (p=2) with h2|h2
    · subst p;exact twenty X HX
    exact descent (by omega) (show 5*p ∣ 10*p from Nat.mul_dvd_mul_right (by decide) p)
      (good_pair (by decide) hp (by unfold tiny;omega)) X HX

/-- Determinant capacity at a composite modulus. -/
theorem composite (hn : 1 < n) (h : ¬n.Prime) (d : ¬tiny n) : Limit n n := by
  obtain ⟨p,hp,u,rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hu : u ≠ 1 := by intro z; rw [z,Nat.mul_one] at h; exact h hp
  obtain ⟨q,hq,r,rfl⟩ := Nat.exists_prime_and_dvd hu
  rw [← Nat.mul_assoc] at hn d ⊢
  intro J _ X HX
  rcases Classical.em (tiny (p*q)) with e|e
  · have hr : r ≠ 1 := by intro z;rw [z,Nat.mul_one] at d;exact d e
    obtain ⟨s,hs,div⟩ := Nat.exists_prime_and_dvd hr
    exact descent (by omega) (Nat.mul_dvd_mul_left (p*q) div) (triple hs e) X HX
  exact descent (by omega) (dvd_mul_right _ _) (good_pair hp hq e) X HX

end LatticeAreas
