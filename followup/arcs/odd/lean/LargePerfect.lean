import LargeDerivatives
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Squarefree.Basic

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p q r : Bi K}

theorem degree_unit (h : IsUnit p) : td p = 0 :=
  natDegree_eq_zero_of_isUnit (h.map spread)

theorem degree_dvd (h : p ∣ q) (n : q ≠ 0) : td p ≤ td q := by
  obtain ⟨r,rfl⟩ := h
  rw [td_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)]
  omega

theorem char_indices (hx : partX p = 0) (hy : partY p = 0)
    {i j : ℕ} (h : (p.coeff i).coeff j ≠ 0) :
    ringChar K ∣ i ∧ ringChar K ∣ j := by
  constructor
  · cases i with
    | zero => exact dvd_zero _
    | succ i =>
      have a := pY_coeff p i j
      rw [hy,coeff_zero,coeff_zero] at a
      exact (ringChar.spec K _).mp ((mul_eq_zero.mp a.symm).resolve_left h)
  cases j with
  | zero => exact dvd_zero _
  | succ j =>
    have a := pX_coeff p i j
    rw [hx,coeff_zero,coeff_zero] at a
    exact (ringChar.spec K _).mp ((mul_eq_zero.mp a.symm).resolve_left h)

theorem inseparable_power [IsAlgClosed K] (hx : partX p = 0) (hy : partY p = 0)
    (hc : (ringChar K).Prime) : ∃ f : Bi K,f^(ringChar K) = p := by
  letI : Fact (ringChar K).Prime := ⟨hc⟩
  change ∃ f, frobenius (Bi K) (ringChar K) f = p
  rw [← RingHom.mem_range]
  rw [bi_sum p]
  apply Subring.sum_mem
  intro i _
  apply Subring.sum_mem
  intro j hj
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := char_indices hx hy (mem_support_iff.mp hj)
  obtain ⟨c,he⟩ := IsAlgClosed.exists_pow_nat_eq ((p.coeff i).coeff j) hc.pos
  refine RingHom.mem_range.mpr ⟨cc c*xx K^b*yy K^a,?_⟩
  rw [frobenius_def,mul_pow,mul_pow,← pow_mul,← pow_mul,← he,cc,cc,map_pow,map_pow,
    Nat.mul_comm b,Nat.mul_comm a,ha,hb]

/-- A prime polynomial over an algebraically closed field has a
nonzero partial derivative, including in positive characteristic. -/
theorem prime_gradient [IsAlgClosed K] (hp : Prime p) : partX p ≠ 0 ∨ partY p ≠ 0 := by
  by_contra! h
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hc|hc
  · obtain ⟨f,hf⟩ := inseparable_power h.1 h.2 hc
    have hsq : Squarefree (f^(ringChar K)) := hf.symm ▸ hp.squarefree
    have hn : ¬ IsUnit f := by
      intro hu
      exact hp.irreducible.not_isUnit (hf ▸ hu.pow (ringChar K))
    have := hsq.eq_zero_or_one_of_pow_of_not_isUnit hn
    have := hc.two_le
    omega
  apply hp.irreducible.not_isUnit
  apply unit_td hp.ne_zero
  apply Nat.eq_zero_of_le_zero
  apply td_le.mpr
  intro i j hi
  by_contra e
  obtain ⟨u,v⟩ := char_indices h.1 h.2 e
  simp only [hc,zero_dvd_iff] at u v
  omega

theorem prime_component [IsAlgClosed K] (hs : Squarefree p) (hr : Prime r) (hd : r ∣ p) :
    ¬r ∣ partX p ∨ ¬ r ∣ partY p := by
  obtain ⟨u,rfl⟩ := hd
  have hu : ¬r ∣ u := fun h => hr.irreducible.not_isUnit
    (hs r (mul_dvd_mul_left r h))
  have hpos : 0 < td r := Nat.pos_of_ne_zero (fun e =>
    hr.irreducible.not_isUnit (unit_td hr.ne_zero e))
  rcases prime_gradient hr with h|h
  · left
    intro hv
    rw [partX_mul] at hv
    have he := hr.dvd_or_dvd ((dvd_add_left (dvd_mul_right r (partX u))).mp hv)
    have := degree_dvd (he.resolve_right hu) h
    have := pX_deg r
    omega
  right
  intro hv
  rw [partY,derivative_mul] at hv
  have he := hr.dvd_or_dvd ((dvd_add_left (dvd_mul_right r (derivative u))).mp hv)
  have hdeg := degree_dvd (he.resolve_right hu) h
  have hh := pY_deg r
  unfold partY at hh
  omega

end Larger

end OddSecants
