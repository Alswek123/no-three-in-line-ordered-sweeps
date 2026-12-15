import LargePerfect

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p q r : Bi K} {z : K × K} {n : ℕ}

def polar (p : Bi K) (a : K) := partX p + cc a * partY p

theorem polar_degree (p : Bi K) (a : K) : td (polar p a) ≤ td p-1 := by
  refine (td_add_le ..).trans (max_le (pX_deg _) ((td_mul_le ..).trans ?_))
  rw [ccdeg,zero_add]
  exact pY_deg _

theorem Thick.polar_mem [Infinite K] (h : Thick z n p) (a : K) :
    Thick z (n-1) (polar p a) := by
  cases n with
  | zero => exact thick_all _ _
  | succ n =>
    obtain ⟨hx,hy⟩ := grad_order h
    exact hx.add (hy.mul_left _)

theorem polar_unique {a b : K}
    (bad : ¬r ∣ partX p ∨ ¬r ∣ partY p) (ha : r ∣ polar p a) (hb : r ∣ polar p b) :
    a=b := by
  by_contra h
  have hd := dvd_sub ha hb
  unfold polar at hd ha
  rw [add_sub_add_left_eq_sub,← sub_mul] at hd
  have hu : IsUnit (cc a - cc b) := by
    unfold cc
    rw [← map_sub,← map_sub,isUnit_C,isUnit_C]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)
  have hy := hu.dvd_mul_left.mp hd
  have hx := (dvd_add_left (dvd_mul_of_dvd_right hy _)).mp ha
  exact bad.elim (fun t => t hx) (fun t => t hy)

theorem polar_avoid [IsAlgClosed K] (hp : Squarefree p) (hq : q ≠ 0)
    (hs : ∀ t, Prime t → t ∣ q → t ∣ p) :
    ∃ s : Finset K,∀ a ∉ s, IsRelPrime q (polar p a) := by
  induction q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ q unitq => exact ⟨∅,fun _ _ => fun _ h _ => isUnit_of_dvd_unit h unitq⟩
  | h₃ q r nq hr ih =>
    obtain ⟨s,he⟩ := ih nq (fun t ht hd => hs t ht (dvd_mul_of_dvd_right hd _))
    by_cases h : ∃ a, r ∣ polar p a
    · obtain ⟨a,ha⟩ := h
      have hbad := prime_component hp hr (hs r hr (dvd_mul_right ..))
      refine ⟨insert a s,?_⟩
      intro b hb
      rw [mem_insert,not_or] at hb
      have hn : ¬r ∣ polar p b := fun hf => hb.1 (polar_unique hbad hf ha)
      exact (hr.irreducible.isRelPrime_iff_not_dvd.mpr hn).mul_left (he b hb.2)
    push_neg at h
    exact ⟨s,fun b hb => (hr.irreducible.isRelPrime_iff_not_dvd.mpr (h b)).mul_left (he b hb)⟩

theorem polar_exists [IsAlgClosed K] (hp : Squarefree p) (hn : ¬IsUnit p)
    (hq : q ≠ 0) (hs : ∀ t, Prime t → t ∣ q → t ∣ p)
    (hd : p ∣ q) :
    ∃ a, polar p a ≠ 0 ∧ IsRelPrime q (polar p a) := by
  obtain ⟨s,he⟩ := polar_avoid hp hq hs
  obtain ⟨a,ha⟩ := Infinite.exists_not_mem_finset s
  have h := he a ha
  exact ⟨a,fun e => hn (h hd (by rw [e];exact dvd_zero _)),h⟩

theorem polar_bound [IsAlgClosed K] (hp : Squarefree p) (hn : ¬IsUnit p)
    (s : Finset (K × K)) (m : K × K → ℕ) (h : ∀ z ∈ s, Thick z (m z) p) :
    ∑ z ∈ s,m z*(m z-1) ≤ td p * (td p-1) := by
  have ne : p ≠ 0 := hp.ne_zero
  obtain ⟨a,ha,hc⟩ := polar_exists hp hn ne (fun _ _ t => t) (dvd_refl _)
  exact (bezout s m (fun z => m z-1) ne ha hc h
    (fun z hz => (h z hz).polar_mem a)).trans (Nat.mul_le_mul_left _ (polar_degree _ _))

end Larger

end OddSecants
