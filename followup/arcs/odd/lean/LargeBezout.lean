import LargeFatDimension

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

def byForm (p : Bi K) (S : Submodule K (Bi K)) : S →ₗ[K] Bi K where
  toFun w := p*w.1
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp [mul_smul_comm]

theorem byForm_inj {p : Bi K} (hp : p ≠ 0) (S : Submodule K (Bi K)) :
    Function.Injective (byForm p S) :=
  fun _ _ h => Subtype.ext (mul_left_cancel₀ hp h)

theorem mult_space {n : ℕ} {p q : Bi K} (h : q ∈ plane K n) :
    p*q ∈ plane K (n+td p) := by
  apply plane_mem.mpr
  rcases plane_mem.mp h with e|e
  · exact Or.inl (by rw [e,mul_zero])
  exact Or.inr ((td_mul_le ..).trans_lt (by omega))

theorem mul_preimage {n : ℕ} {p q : Bi K} (hp : p ≠ 0)
    (h : p*q ∈ plane K (n+td p)) : q ∈ plane K n := by
  by_cases hq : q = 0
  · rw [hq];exact (plane K n).zero_mem
  have d := (plane_mem.mp h).resolve_left (mul_ne_zero hp hq)
  rw [td_mul hp hq] at d
  exact plane_mem.mpr (Or.inr (by omega))

theorem tri_cross (n d e : ℕ) :
    tri (n+d+e)+tri n = tri (n+d)+tri (n+e)+d*e := by
  nlinarith only [tri_twice (n+d+e),tri_twice n,tri_twice (n+d),tri_twice (n+e)]

theorem tri_plus (d e : ℕ) :
    tri (d+e) = tri d+tri e+d*e := by simpa [tri] using tri_cross 0 d e

/-- A finite, multiplicity-sensitive affine Bézout inequality.
The proof uses dimensions of spaces with prescribed fat points. -/
theorem bezout [Infinite K] (s : Finset (K × K)) (a b : K × K → ℕ)
    {p q : Bi K} (hp : p ≠ 0) (hq : q ≠ 0) (cop : IsRelPrime p q)
    (ha : ∀ z ∈ s,Thick z (a z) p) (hb : ∀ z ∈ s,Thick z (b z) q) :
    ∑ z ∈ s,a z*b z ≤ td p * td q := by
  let n := ∑ z ∈ s,(a z+b z)
  let A := vanish s b (n+td q)
  let B := vanish s a (n+td p)
  let T := vanish s (fun z => a z+b z) (n+td p+td q)
  let U := LinearMap.range (byForm p A)
  let V := LinearMap.range (byForm q B)
  have hu : U ≤ T := by
    rintro _ ⟨w,rfl⟩
    refine ⟨?_,fun z hz => (ha z hz).mul (w.property.2 z hz)⟩
    rw [Nat.add_right_comm]
    exact mult_space w.property.1
  have hv : V ≤ T := by
    rintro _ ⟨w,rfl⟩
    refine ⟨mult_space w.property.1,?_⟩
    intro z hz
    change Thick z (a z+b z) (q*w.val)
    rw [Nat.add_comm]
    exact (hb z hz).mul (w.property.2 z hz)
  have hsmall : finrank K (U ⊓ V : Submodule K (Bi K)) ≤ tri n := by
    rw [← plane_rank (K:=K) n]
    apply in_image_bound (K:=K) (V:=Bi K) (A:=plane K n) _ (timesBi (p*q) n)
    intro r hr
    obtain ⟨x,hx⟩ := hr.1
    obtain ⟨y,hy⟩ := hr.2
    change p*x.val = r at hx
    change q*y.val = r at hy
    have hd : p ∣ y.val := cop.dvd_of_dvd_mul_left ⟨x.val,hy.trans hx.symm⟩
    obtain ⟨w,hw⟩ := hd
    have hdw : w ∈ plane K n := mul_preimage hp (by rw [← hw];exact y.property.1)
    refine ⟨⟨w,hdw⟩,?_⟩
    change p*q*w = r
    rw [← hy,hw]
    ring
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hu' : finrank K U = finrank K A := LinearMap.finrank_range_of_inj (byForm_inj hp A)
  have hv' : finrank K V = finrank K B := LinearMap.finrank_range_of_inj (byForm_inj hq B)
  rw [hu',hv'] at hdim
  have htop : finrank K (U ⊔ V : Submodule K (Bi K)) ≤ finrank K T :=
    Submodule.finrank_mono (sup_le hu hv)
  have ht : finrank K T + ∑ z ∈ s,tri (a z+b z) ≤ tri (n+td p+td q) :=
    vanish_upper s (fun z => a z+b z) _ (by change n ≤ _;omega)
  have ax : tri (n+td q) ≤ finrank K A + ∑ z ∈ s,tri (b z) :=
    vanish_lower s b (n+td q)
  have bx : tri (n+td p) ≤ finrank K B + ∑ z ∈ s,tri (a z) :=
    vanish_lower s a (n+td p)
  rw [sum_congr rfl (g:=fun z => tri (a z)+tri (b z)+a z*b z)
    (fun z _ => tri_plus _ _),sum_add_distrib,sum_add_distrib] at ht
  have := tri_cross n (td p) (td q)
  omega

end Larger

end OddSecants
