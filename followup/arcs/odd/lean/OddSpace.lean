import OddDegree
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
open Polynomial Finset Module
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
namespace OddSecants
variable {K : Type*} [Field K]

/-- Polynomials of total degree strictly below n. -/
def plane (K : Type*) [Field K] (n : ℕ) : Submodule K (Bi K) where
  carrier := {p | p = 0 ∨ td p < n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro p q (rfl|hp) (rfl|hq) <;> simp only [Set.mem_setOf_eq, zero_add,add_zero]
    · exact Or.inl trivial
    · exact Or.inr hq
    · exact Or.inr hp
    · exact Or.inr (lt_of_le_of_lt (td_add_le _ _) (max_lt hp hq))
  smul_mem' := by
    rintro a p (rfl|hp)
    · exact Or.inl (smul_zero a)
    right
    have f : a • p = C (C a) * p := by
      rw [← Polynomial.smul_eq_C_mul,← IsScalarTower.algebraMap_smul K[X] a p]
      rfl
    rw [f]
    exact lt_of_le_of_lt (td_mul_le _ _) (by simpa)

theorem plane_mem {p : Bi K} {n : ℕ} :
    p ∈ plane K n ↔ p = 0 ∨ td p < n := Iff.rfl

theorem plane_succ {p : Bi K} {d : ℕ} :
    p ∈ plane K (d+1) ↔ td p ≤ d := by
  rw [plane_mem]
  constructor
  · rintro (rfl|h)
    · simp
    exact Nat.le_of_lt_succ h
  · exact fun h => Or.inr (Nat.lt_succ_of_le h)

@[simp] theorem plane_zero (K : Type*) [Field K] : plane K 0 = ⊥ := by
  ext1 p
  simp [plane_mem]

theorem line_succ {p : K[X]} {d : ℕ} :
    p ∈ degreeLT K (d+1) ↔ p.natDegree ≤ d := by
  by_cases h : p = 0
  · simp [h]
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt h]
  exact Nat.lt_succ_iff

theorem line_smul (r : K) (p : K[X]) : C (r • p) = r • (C p : Bi K) := by
  rw [← IsScalarTower.algebraMap_smul K[X] r (C p),
    Polynomial.smul_eq_C_mul,Polynomial.smul_eq_C_mul,map_mul]
  rfl

def joinMap (K : Type*) [Field K] (n : ℕ) :
    (degreeLT K (n+1) × plane K n) →ₗ[K] plane K (n+1) where
  toFun x := ⟨C x.1.1 + X*x.2.1, by
    rw [plane_succ]
    apply le_trans (td_add_le _ _)
    apply max_le
    · rw [td_C]
      exact line_succ.mp x.1.2
    rcases plane_mem.mp x.2.2 with h|h
    · simp [h]
    exact (td_mul_le _ _).trans (by rw [td_X]; omega)⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add,Submodule.coe_add,map_add,mul_add]
    ring
  map_smul' a x := by
    apply Subtype.ext
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,
      line_smul,smul_add,mul_smul_comm]

theorem join_bij (K : Type*) [Field K] (n : ℕ) : Function.Bijective (joinMap K n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨p,q⟩ h
    have eq : C p.val + X*q.val = 0 := congrArg Subtype.val h
    have hp : p.val = 0 := by simpa using congrArg (Polynomial.eval 0) eq
    have hq : q.val = 0 := by simpa [hp] using eq
    exact Prod.ext (Subtype.ext hp) (Subtype.ext hq)
  · rintro ⟨p,h⟩
    rw [plane_succ] at h
    let a := p.eval 0
    have ha : a.natDegree ≤ n := (td_eval (by simp : (0:K[X]).natDegree ≤ 1)).trans h
    have dv : X ∣ p - C a := by
      simpa [a] using (X_sub_C_dvd_sub_C_eval (a:=(0:K[X])) (p:=p))
    obtain ⟨q,hq⟩ := dv
    have hq' : q ∈ plane K n := by
      rw [plane_mem]
      by_cases hz : q = 0
      · exact Or.inl hz
      have h1 := (td_sub_le p (C a)).trans (max_le h (by simpa))
      rw [hq,td_mul X_ne_zero hz,td_X] at h1
      right
      omega
    refine ⟨(⟨a,line_succ.mpr ha⟩,⟨q,hq'⟩),Subtype.ext ?_⟩
    change C a + X*q = p
    rw [← hq]
    abel

instance line_finite (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
  FiniteDimensional.of_injective (degreeLTEquiv K n).toLinearMap
    (degreeLTEquiv K n).injective

theorem finite_pair (F : Type*) [Field F] (V W : Type*) [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Module.Finite F V] [Module.Finite F W] :
    Module.Finite F (V × W) := by infer_instance

instance plane_free (n : ℕ) : Module.Free K (plane K n) := Module.Free.of_divisionRing K (plane K n)

instance plane_finite (n : ℕ) : FiniteDimensional K (plane K n) := by
  induction n with
  | zero => rw [plane_zero]; infer_instance
  | succ n ih =>
    letI : FiniteDimensional K (plane K n) := ih
    letI : Module.Finite K (degreeLT K (n+1) × plane K n) := finite_pair K (degreeLT K (n+1)) (plane K n)
    exact Module.Finite.of_surjective (joinMap K n) (join_bij K n).2

def tri (n : ℕ) := n*(n+1)/2

theorem tri_twice (n : ℕ) : 2*tri n = n*(n+1) := by
  unfold tri
  rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
  · have : n*(n+1) = 2*(k*(n+1)) := by rw [h]; ring
    rw [this]; omega
  · have : n*(n+1) = 2*(n*(k+1)) := by rw [h]; ring
    rw [this]; omega

theorem tri_succ (n : ℕ) : tri (n+1) = n+1 + tri n := by
  have := tri_twice (n+1)
  have := tri_twice n
  nlinarith

@[simp] theorem line_rank (n : ℕ) : finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq,finrank_pi,Fintype.card_fin]

@[simp] theorem plane_rank (n : ℕ) : finrank K (plane K n) = tri n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [← (LinearEquiv.ofBijective _ (join_bij K n)).finrank_eq,finrank_prod (R:=K) (M:=degreeLT K (n+1)) (M':=plane K n),
      line_rank,ih,tri_succ]

end OddSecants
