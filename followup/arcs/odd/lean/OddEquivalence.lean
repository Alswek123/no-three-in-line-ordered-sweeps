import OddSecants
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Identify the concrete plane with Mathlib's projective space in any basis. -/
def project (e : Vec F ≃ₗ[F] V) (x : PG F) : Projectivization F V :=
  Projectivization.mk F (e (rep x)) (by rw [Ne,e.map_eq_zero_iff]; exact rep_ne x)

theorem project_bij (e : Vec F ≃ₗ[F] V) : Function.Bijective (project e) := by
  constructor
  · intro x y h
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    have e' : a • rep y = rep x := e.injective (by rw [map_smul,ha])
    have nz : a ≠ 0 := fun v => rep_ne x (by rw [← e',v,zero_smul])
    exact rep_unique (a:=1) one_ne_zero nz (by rw [one_smul,e'])
  intro p
  induction p using Projectivization.ind with
  | _ v hv =>
    have nz : e.symm v ≠ 0 := by rw [Ne,e.symm.map_eq_zero_iff]; exact hv
    obtain ⟨a,_,ha⟩ := canonical nz
    refine ⟨normalize (e.symm v),(Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨a,?_⟩⟩
    rw [ha,map_smul,LinearEquiv.apply_symm_apply]

def projEquiv (e : Vec F ≃ₗ[F] V) : PG F ≃ Projectivization F V :=
  Equiv.ofBijective _ (project_bij e)

theorem subspace (e : Vec F ≃ₗ[F] V) (p : PG F) (H : Submodule F V) :
    (projEquiv e p).submodule ≤ H ↔ e (rep p) ∈ H := by
  change (project e p).submodule ≤ H ↔ _
  rw [project,Projectivization.submodule_mk,Submodule.span_singleton_le_iff_mem]

def dotForm (u : Vec F) : Dual F (Vec F) where
  toFun := pairing u
  map_add' := by intros; simp [pairing]; ring
  map_smul' := by intros; simp [pairing]; ring

theorem dotForm_ne {u : Vec F} (h : u ≠ 0) : dotForm u ≠ 0 := by
  intro hf
  have a := LinearMap.congr_fun hf (1,0,0)
  have b := LinearMap.congr_fun hf (0,1,0)
  have c := LinearMap.congr_fun hf (0,0,1)
  simp [dotForm,pairing] at a b c
  exact h (Prod.ext a (Prod.ext b c))

theorem exists_dotForm (l : Dual F (Vec F)) : ∃ u, dotForm u = l := by
  refine ⟨(l (1,0,0), l (0,1,0), l (0,0,1)),?_⟩
  apply LinearMap.ext
  rintro ⟨x,y,z⟩
  have h : ((x,y,z) : Vec F) = x • ((1,0,0) : Vec F) + y • ((0,1,0) : Vec F)
      + z • ((0,0,1) : Vec F) := by simp [Prod.ext_iff]
  conv_rhs => rw [h,map_add,map_add,map_smul,map_smul,map_smul]
  simp [dotForm,pairing,mul_comm]

theorem vec_dim (F : Type*) [Field F] : finrank F (Vec F) = 3 := by
  rw [finrank_prod,finrank_prod,finrank_self]

variable [FiniteDimensional F V]

theorem ker_description (d : finrank F V = 3) (H : Submodule F V) :
    finrank F H = 2 ↔ ∃ l : Dual F V, l ≠ 0 ∧ LinearMap.ker l = H := by
  constructor
  · intro dim
    have eq : finrank F (V ⧸ H) = finrank F F := by
      rw [H.finrank_quotient,d,dim,finrank_self]
    let e := LinearEquiv.ofFinrankEq (R:=F) (V ⧸ H) F eq
    let l := e.toLinearMap.comp H.mkQ
    have hk : LinearMap.ker l = H := by
      ext v
      rw [LinearMap.mem_ker,show l v = e (H.mkQ v) from rfl,e.map_eq_zero_iff,
        Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    refine ⟨l,?_,hk⟩
    intro hz
    have ht : H = ⊤ := hk.symm.trans (LinearMap.ker_eq_top.mpr hz)
    rw [ht,finrank_top,d] at dim
    contradiction
  rintro ⟨l,hn,rfl⟩
  have := Dual.finrank_ker_add_one_of_ne_zero hn
  omega

end OddSecants
