import LargeTangent

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

abbrev xx (K : Type*) [Field K] : Bi K := C X
abbrev yy (K : Type*) [Field K] : Bi K := X
abbrev scalar (K : Type*) [Field K] : K →+* Bi K := C.comp C

def applyAt {R : Type*} [CommRing R] (f : K →+* R) (a b : R) : Bi K →+* R :=
  eval₂RingHom (eval₂RingHom f a) b

section
variable {R : Type*} [CommRing R] (f : K →+* R) (a b : R)

@[simp] theorem at_cc (v : K) : applyAt f a b (cc v) = f v := by simp [applyAt,cc]
@[simp] theorem at_x : applyAt f a b (xx K) = a := by simp [applyAt,xx]
@[simp] theorem at_y : applyAt f a b (yy K) = b := by simp [applyAt,yy]

theorem hom_ext {u v : Bi K →+* R} (hc : ∀ x, u (cc x)=v (cc x))
    (hx : u (xx K)=v (xx K)) (hy : u (yy K)=v (yy K)) : u=v :=
  Polynomial.ringHom_ext' (Polynomial.ringHom_ext hc hx) hy
end

theorem bi_sum (p : Bi K) :
    p = ∑ i ∈ p.support,∑ j ∈ (p.coeff i).support,
      cc ((p.coeff i).coeff j) * xx K ^ j * yy K ^ i := by
  calc
    _ = ∑ i ∈ p.support,C (p.coeff i) * yy K ^ i := p.as_sum_support_C_mul_X_pow
    _ = _ := by
      apply sum_congr rfl
      intro i _
      conv_lhs => rw [(p.coeff i).as_sum_support_C_mul_X_pow,map_sum,sum_mul]
      apply sum_congr rfl
      intro j _
      rw [map_mul,map_pow]
      rfl

theorem sum_deg {ι : Type*} (s : Finset ι) (v : ι → Bi K) {d : ℕ}
    (h : ∀ i ∈ s,td (v i) ≤ d) : td (∑ i ∈ s,v i) ≤ d := by
  exact sum_induction v (fun x => td x ≤ d)
    (fun x y hx hy => (td_add_le x y).trans (max_le hx hy)) (by simp) h

theorem indices {p : Bi K} {i j : ℕ} (_hi : i ∈ p.support)
    (hj : j ∈ (p.coeff i).support) : i+j ≤ td p := by
  by_contra! h
  exact (mem_support_iff.mp hj) (td_le.mp le_rfl i j h)

theorem eval_deg {a b : Bi K} {d : ℕ} (ha : td a ≤ d) (hb : td b ≤ d) (p : Bi K) :
    td (applyAt (scalar K) a b p) ≤ td p*d := by
  conv_lhs => rw [bi_sum p,map_sum]
  apply sum_deg
  intro i hi
  rw [map_sum]
  apply sum_deg
  intro j hj
  rw [map_mul,map_mul,map_pow,map_pow,at_cc,at_x,at_y]
  change td (cc _ * _ * _) ≤ _
  refine (td_mul_le ..).trans ((Nat.add_le_add (td_mul_le ..) (td_pow_le ..)).trans ?_)
  rw [ccdeg,zero_add]
  apply (Nat.add_le_add ((td_pow_le ..).trans (Nat.mul_le_mul_left j ha))
    (Nat.mul_le_mul_left i hb)).trans
  rw [← Nat.add_mul,Nat.add_comm]
  exact Nat.mul_le_mul_right _ (indices hi hj)

def switch (K : Type*) [Field K] := applyAt (scalar K) (yy K) (xx K)

@[simp] theorem switch_x : switch K (xx K) = yy K := at_x ..
@[simp] theorem switch_y : switch K (yy K) = xx K := at_y ..
@[simp] theorem switch_cc (v : K) : switch K (cc v) = cc v := at_cc ..

theorem switch_inv (p : Bi K) : switch K (switch K p) = p := by
  have e : (switch K).comp (switch K) = RingHom.id _ := by
    apply hom_ext <;> simp
  exact DFunLike.congr_fun e p

theorem switch_deg (p : Bi K) : td (switch K p) = td p := by
  have h (v : Bi K) : td (switch K v) ≤ td v := by
    simpa only [mul_one] using eval_deg (d:=1) (a:=yy K) (b:=xx K)
      (by simp [yy]) (by simp [xx]) v
  exact le_antisymm (h p) (by simpa only [switch_inv] using h (switch K p))

theorem switch_coeff (p : Bi K) (i j : ℕ) :
    ((switch K p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
    | monomial l c =>
      have he : switch K (monomial k (monomial l c)) = monomial l (monomial k c) := by
        have mon (a b : ℕ) : monomial a (monomial b c) = cc c * xx K ^ b * yy K ^ a := by
          rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,map_mul,map_pow]
          rfl
        rw [mon,mon,map_mul,map_mul,map_pow,map_pow,switch_cc,switch_x,switch_y]
        ring
      rw [he,coeff_monomial,coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

end Larger

end OddSecants
