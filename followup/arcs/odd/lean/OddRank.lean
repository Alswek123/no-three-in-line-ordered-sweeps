import OddSpace
import OddLines

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

section Bounds
variable {V W A : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup A] [Module K A]

theorem in_image_bound (S : Submodule K V) (g : A →ₗ[K] V) [FiniteDimensional K A]
    (h : ∀ x ∈ S, ∃ a, g a = x) :
    finrank K S ≤ finrank K A :=
  (Submodule.finrank_mono (show S ≤ LinearMap.range g from fun x hx => h x hx)).trans
    (LinearMap.finrank_range_le g)

theorem loss_bound [FiniteDimensional K V] [FiniteDimensional K A]
    (S : Submodule K V) (f : V →ₗ[K] W) (g : A →ₗ[K] W)
    (h : ∀ x ∈ S, ∃ a, g a = f x) :
    finrank K S ≤ finrank K (S ⊓ LinearMap.ker f : Submodule K V) + finrank K A := by
  let hmap := f.domRestrict S
  have hu : finrank K (LinearMap.range hmap) ≤ finrank K A := by
    apply in_image_bound _ g
    rintro _ ⟨x,rfl⟩
    exact h x x.property
  have hker : finrank K (LinearMap.ker hmap) =
      finrank K (S ⊓ LinearMap.ker f : Submodule K V) := by
    let j := S.subtype.domRestrict (LinearMap.ker hmap)
    have ji : Function.Injective j :=
      S.subtype_injective.comp (LinearMap.ker hmap).subtype_injective
    rw [← LinearMap.finrank_range_of_inj ji]
    have he : LinearMap.range j = S ⊓ LinearMap.ker f := by
      change LinearMap.range (S.subtype.comp (LinearMap.ker hmap).subtype) = _
      rw [LinearMap.range_comp,Submodule.range_subtype]
      unfold hmap
      rw [LinearMap.ker_domRestrict,Submodule.map_comap_eq,Submodule.range_subtype]
    rw [he]
  have := LinearMap.finrank_range_add_finrank_ker hmap
  omega

end Bounds

abbrev Pairs (K : Type*) [Field K] (d : ℕ) :=
  (plane K (d+1)) × (plane K (d+1))

instance pairs_fin (d : ℕ) : FiniteDimensional K (Pairs K d) :=
  finite_pair K (plane K (d+1)) (plane K (d+1))

theorem pairs_rank (K : Type*) [Field K] (d : ℕ) :
    finrank K (Pairs K d) = 2*tri (d+1) := by
  unfold Pairs
  rw [finrank_prod (R:=K) (M:=plane K (d+1)) (M':=plane K (d+1)),plane_rank,two_mul]

variable {ι : Type*}

/-- The two squares come from the numerator and denominator of a tangent function. -/
structure Data (ι K : Type*) [Field K] where
  L : Graphs ι K
  T : ι → K[X]
  D : ι → K[X]
  h : ι → ℕ
  hT : ∀ i, (T i).natDegree ≤ h i
  hD : ∀ i, (D i).natDegree ≤ h i
  Tn : ∀ i, T i ≠ 0
  Dn : ∀ i, D i ≠ 0

namespace Data
variable (R : Data ι K)

def err (i : ι) (g u : Bi K) : K[X] :=
  (R.T i)^2 * u.eval (R.L.line i) - (R.D i)^2 * g.eval (R.L.line i)

def fit (s : Finset ι) (g u : Bi K) : Prop := ∀ i ∈ s,R.err i g u = 0

def step (d : ℕ) (i : ι) : Pairs K d →ₗ[K] K[X] where
  toFun z := R.err i z.1.1 z.2.1
  map_add' z w := by
    simp only [err,Prod.fst_add,Prod.snd_add,Submodule.coe_add,eval_add,mul_add]
    abel
  map_smul' a z := by
    simp only [err,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,eval_smul,
      RingHom.id_apply,mul_smul_comm,smul_sub]

def solutions (s : Finset ι) (d : ℕ) : Submodule K (Pairs K d) where
  carrier := {z | R.fit s z.1.1 z.2.1}
  zero_mem' := fun i _ => map_zero (R.step d i)
  add_mem' := by
    intro z w hz hw i hi
    change (R.step d i) (z+w) = 0
    rw [map_add, show R.step d i z = 0 from hz i hi,
      show R.step d i w = 0 from hw i hi,zero_add]
  smul_mem' := by
    intro r z hz i hi
    change (R.step d i) (r • z) = 0
    rw [map_smul, show R.step d i z = 0 from hz i hi,smul_zero]

theorem sol_mem {z : Pairs K d} {s : Finset ι} :
    z ∈ R.solutions s d ↔ R.fit s z.1.1 z.2.1 := Iff.rfl

theorem sol_insert (d : ℕ) (i : ι) (s : Finset ι) :
    R.solutions (insert i s) d = R.solutions s d ⊓ LinearMap.ker (R.step d i) := by
  ext1 z
  rw [Submodule.mem_inf,LinearMap.mem_ker,sol_mem,sol_mem]
  change R.fit _ _ _ ↔ _ ∧ R.err i _ _ = 0
  simp [fit,and_comm]

def Compatible : Prop :=
  ∀ (s : Finset ι) (i : ι), i ∉ s → ∀ g u, R.fit s g u →
    (∏ j ∈ s,(R.L.line i - R.L.line j)) ∣ R.err i g u

theorem step_deg (i : ι) {d : ℕ} (z : Pairs K d) :
    (R.step d i z).natDegree ≤ 2 * R.h i + d := by
  change (R.err i _ _).natDegree ≤ _
  unfold err
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (add_le_add
      (by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ (R.hT i))
      ((td_eval (R.L.small i)).trans (plane_succ.mp z.2.2)))
  · exact natDegree_mul_le.trans (add_le_add
      (by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ (R.hD i))
      ((td_eval (R.L.small i)).trans (plane_succ.mp z.1.2)))

end Data
end OddSecants
