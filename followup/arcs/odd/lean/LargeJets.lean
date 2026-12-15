import OddContradiction

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

/-- Values at affine points. -/
def value (z : K × K) : Bi K →+* K := (evalRingHom z.1).comp (evalRingHom (C z.2))

theorem on_path {z : K × K} {b : K[X]} (hb : b.eval z.1 = z.2) (p : Bi K) :
    (p.eval b).eval z.1 = value z p :=
  Pencil.eval_same (c:=C z.2) (a:=z.1) (by rw [hb,eval_C]) p

/-- Vanishing of order n at z, tested on polynomial graphs through z. -/
def Thick (z : K × K) (n : ℕ) (p : Bi K) : Prop :=
  ∀ b : K[X], b.eval z.1 = z.2 → (X-C z.1)^n ∣ p.eval b

variable {p q : Bi K} {z : K × K} {m n : ℕ}

theorem thick_zero (z : K × K) (n : ℕ) : Thick z n 0 := by
  intro b _
  rw [eval_zero]
  exact dvd_zero _

theorem thick_all (z : K × K) (p : Bi K) : Thick z 0 p := by
  intro b _
  simp

theorem thick_one : Thick z 1 p ↔ value z p = 0 := by
  constructor
  · intro h
    have t := h (C z.2) eval_C
    rw [pow_one,dvd_iff_isRoot,IsRoot.def] at t
    exact t
  intro h b hb
  rw [pow_one,dvd_iff_isRoot,IsRoot.def,on_path hb,h]

theorem Thick.weaken (h : Thick z n p) (e : m ≤ n) : Thick z m p :=
  fun b hb => (pow_dvd_pow _ e).trans (h b hb)

theorem Thick.sub (h : Thick z m p) (k : Thick z m q) : Thick z m (p-q) := by
  intro b hb
  rw [eval_sub]
  exact dvd_sub (h b hb) (k b hb)

theorem Thick.add (h : Thick z m p) (k : Thick z m q) : Thick z m (p+q) := by
  intro b hb
  rw [eval_add]
  exact dvd_add (h b hb) (k b hb)

theorem Thick.mul (h : Thick z m p) (k : Thick z n q) : Thick z (m+n) (p*q) := by
  intro b hb
  rw [eval_mul,pow_add]
  exact mul_dvd_mul (h b hb) (k b hb)

theorem Thick.mul_left (h : Thick z m p) (q : Bi K) : Thick z m (q*p) := by
  simpa only [zero_add] using (thick_all z q).mul h

theorem Thick.mul_right (h : Thick z m p) (q : Bi K) : Thick z m (p*q) :=
  (thick_all z q) |> h.mul

theorem Thick.of_mul (h : Thick z m (p*q)) (hp : value z p ≠ 0) : Thick z m q := by
  intro b hb
  have hv : (p.eval b).eval z.1 ≠ 0 := by rw [on_path hb];exact hp
  have d := h b hb
  rw [eval_mul] at d
  exact (root_coprime hv).pow_left.dvd_of_dvd_mul_left d

def fat (z : K × K) (n : ℕ) : Submodule K (Bi K) where
  carrier := {p | Thick z n p}
  zero_mem' := thick_zero _ _
  add_mem' := by intro a b h k;exact Thick.add h k
  smul_mem' := by
    intro r p h
    have f : r • p = C (C r) * p := by
      rw [← Polynomial.smul_eq_C_mul,← IsScalarTower.algebraMap_smul K[X] r p]
      rfl
    rw [f]
    exact Thick.mul_left h _

theorem mem_fat : p ∈ fat z n ↔ Thick z n p := Iff.rfl

theorem representative (z : K × K) (n : ℕ) (p : Bi K) :
    ∃ q ∈ plane K n, Thick z n (p-q) := by
  induction n generalizing p with
  | zero => exact ⟨0,Submodule.zero_mem _,thick_all _ _⟩
  | succ n ih =>
    let f := p.eval (C z.2)
    obtain ⟨g,hg⟩ := X_sub_C_dvd_sub_C_eval (a:=C z.2) (p:=p)
    change p - C f = DY z * g at hg
    obtain ⟨r,hr,er⟩ := ih g
    let d : K[X] := (X-C z.1)^(n+1)
    have hd : d.natDegree = n+1 := by simp [d]
    have hm : d.Monic := (monic_X_sub_C _).pow _
    have hne : d ≠ 1 := fun e => by simp [e] at hd
    let w := f %ₘ d
    have hw : w.natDegree ≤ n := by
      have := natDegree_modByMonic_lt f hm hne
      rw [hd] at this
      exact Nat.le_of_lt_succ this
    refine ⟨C w+DY z*r,plane_succ.mpr ?_,?_⟩
    · apply (td_add_le ..).trans
      rw [td_C]
      refine max_le hw ?_
      rcases plane_mem.mp hr with h|h
      · simp [h]
      apply (td_mul_le ..).trans
      rw [dydeg]
      omega
    have hx : Thick z (n+1) (C f-C w) := by
      intro b _
      rw [eval_sub,eval_C,eval_C,show w = _ from modByMonic_eq_sub_mul_div f hm,
        sub_sub_cancel]
      exact dvd_mul_right d _
    have hy : Thick z 1 (DY z) := by
      intro b hb
      rw [pow_one,DY,eval_sub,eval_X,eval_C,dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,hb,sub_self]
    rw [show p-(C w+DY z*r) = (C f-C w) + DY z*(g-r) by linear_combination hg,
      Nat.add_comm n 1]
    exact (hx.weaken (by omega)).add (hy.mul er)

end Larger

end OddSecants
