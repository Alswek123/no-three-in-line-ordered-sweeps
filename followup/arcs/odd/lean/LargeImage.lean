import LargeGauss

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p : Bi K}

def restr {ι : Type*} (n : ℕ) (f : ι → K × K) (g : ι → K) :
    plane K n →ₗ[K] (ι → K) where
  toFun q i := value (f i) q.1 * g i
  map_add' x y := by ext i; simp [add_mul]
  map_smul' r x := by
    have h : r • x.1 = cc r * x.1 := by
      rw [cc,← Polynomial.smul_eq_C_mul,← IsScalarTower.algebraMap_smul K[X] r x.1]
      rfl
    ext i
    simp [h,mul_assoc]

def onChart (p : Bi K) (m : ℕ) : plane K m →ₗ[K] (chart p → K) :=
  restr m (fun z => z.1) (fun _ => 1)

def onDual (p : Bi K) (n : ℕ) : plane K (n+1) →ₗ[K] (chart p → K) :=
  restr (n+1) (fun z => dual p z.1) (fun z => value z.1 (partY p)^n)

theorem image_le (p : Bi K) (n : ℕ) :
    LinearMap.range (onDual p n) ≤ LinearMap.range (onChart p (n*(td p-1)+1)) := by
  rintro _ ⟨Q,rfl⟩
  have h := plane_succ.mp Q.property
  refine ⟨⟨tangentNum p n Q.val,plane_succ.mpr (tan_degree h)⟩,?_⟩
  ext z
  change value z.val _ * 1 = value _ Q.val * _
  rw [mul_one,val_num z.property h]

theorem onDual_zero {n : ℕ} {Q : plane K (n+1)} (h : Q ∈ LinearMap.ker (onDual p n)) :
    Almost (tangents p) Q.val := by
  apply almost_of_all
  rintro _ ⟨z,hz,rfl⟩
  have hq : value (dual p z) Q.val * value z (partY p)^n = 0 :=
    congrFun (LinearMap.mem_ker.mp h) ⟨z,hz⟩
  exact (mul_eq_zero.mp hq).resolve_right (pow_ne_zero _ hz.2)

theorem ker_dim_le {V W A : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] [FiniteDimensional K V]
    (f : V →ₗ[K] W) (g : A →ₗ[K] V) (hi : Function.Injective g)
    (h : LinearMap.range g ≤ LinearMap.ker f) :
    finrank K A ≤ finrank K (LinearMap.ker f) := by
  rw [← LinearMap.finrank_range_of_inj hi]
  exact Submodule.finrank_mono h

theorem onChart_rank (hp : p ≠ 0) (m : ℕ) (hm : td p ≤ m) :
    finrank K (LinearMap.range (onChart p m)) ≤ td p * m := by
  let v := byForm p (plane K (m-td p))
  have mem : ∀ a,v a ∈ plane K m := by
    intro a
    have e := mult_space (p:=p) a.property
    rw [Nat.sub_add_cancel hm] at e
    exact e
  let w := v.codRestrict (plane K m) mem
  have wi : Function.Injective w := fun _ _ e => byForm_inj hp _ (congrArg Subtype.val e)
  have wk : LinearMap.range w ≤ LinearMap.ker (onChart p m) := by
    rintro _ ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext z
    change value z.1 (p*a.1) * 1 = 0
    rw [map_mul,z.property.1,zero_mul,zero_mul]
  have k := ker_dim_le (K:=K) (V:=plane K m) (W:=chart p → K) (A:=plane K (m-td p))
    (onChart p m) w wi wk
  rw [plane_rank] at k
  have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=plane K m) (V₂:=chart p → K) (onChart p m)
  rw [plane_rank,tri_split hm] at h
  have l : tri (td p) ≤ td p*td p := by nlinarith [tri_twice (td p),Nat.le_self_pow (by decide : 2≠0) (td p)]
  have e := congrArg (fun x => td p*x) (Nat.add_sub_of_le hm)
  dsimp at e
  rw [Nat.mul_add] at e
  omega

theorem dual_lower (hp : p ≠ 0) (n : ℕ) (hn : 0 < n) :
    tri (n+1) ≤ finrank K (LinearMap.ker (onDual p n)) + td p * (n*(td p-1)+1) := by
  have hm : td p ≤ n*(td p-1)+1 := by
    have h := Nat.mul_le_mul_right (td p-1) (show 1 ≤ n from hn)
    rw [one_mul] at h
    omega
  have h := (Submodule.finrank_mono (image_le p n)).trans (onChart_rank hp _ hm)
  have he := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=plane K (n+1)) (V₂:=chart p → K) (onDual p n)
  rw [plane_rank] at he
  omega

end Larger

end OddSecants
