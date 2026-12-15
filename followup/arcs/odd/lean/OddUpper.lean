import OddMinimal

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

theorem tri_split {e M : ℕ} (he : e ≤ M) :
    tri M = tri e + tri (M-e) + e*(M-e) := by
  generalize hn : M-e = n
  have hm : M = e+n := by omega
  rw [hm]
  nlinarith [tri_twice (e+n),tri_twice e,tri_twice n]

def timesBi (p : Bi K) (n : ℕ) : plane K n →ₗ[K] Bi K where
  toFun w := p*w.1
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp [mul_smul_comm]

def detMap (g u : Bi K) (d : ℕ) : Pairs K d →ₗ[K] Bi K where
  toFun z := z.1.1*u-z.2.1*g
  map_add' _ _ := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_mul]
    abel
  map_smul' _ _ := by
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,
      smul_mul_assoc,smul_sub]

def pairMul {d e : ℕ} (he : e ≤ d) {g u : Bi K} (hg : td g ≤ e) (hu : td u ≤ e) :
    plane K (d+1-e) →ₗ[K] Pairs K d where
  toFun x :=
    (⟨x.val*g,plane_succ.mpr (by
       apply (td_mul_le _ _).trans
       rcases plane_mem.mp x.property with h|h
       · rw [h,td_zero]; omega
       omega)⟩,
     ⟨x.val*u,plane_succ.mpr (by
       apply (td_mul_le _ _).trans
       rcases plane_mem.mp x.property with h|h
       · rw [h,td_zero]; omega
       omega)⟩)
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [add_mul]
  map_smul' a x := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [smul_mul_assoc]

namespace Data
variable {ι : Type*} (R : Data ι K)

theorem det_dvd {s : Finset ι} {g u a b : Bi K} (h : R.fit s g u) (k : R.fit s a b) :
    (∏ i ∈ s,R.L.eqn i) ∣ a*u-b*g := by
  apply R.L.prod_dvd
  intro i hi
  apply mul_left_cancel₀ (pow_ne_zero 2 (R.Dn i))
  rw [eval_sub,eval_mul,eval_mul,mul_zero]
  have h1 := h i hi
  have h2 := k i hi
  unfold err at h1 h2
  linear_combination b.eval (R.L.line i) * h1 - u.eval (R.L.line i) * h2

theorem det_values {s : Finset ι} {e d : ℕ} (hm : s.card = d+1) {g u : Bi K}
    (h : R.Least s e g u) (z : Pairs K d) (hz : z ∈ R.solutions s d) :
    ∃ a, timesBi (∏ i ∈ s,R.L.eqn i) e a = detMap g u d z := by
  let f := ∏ i ∈ s,R.L.eqn i
  have hn : f ≠ 0 := prod_ne_zero_iff.mpr fun i _ => R.L.eqn_ne i
  have hdeg : td f = d+1 := (R.L.prod_deg s).trans hm
  have hdv : f ∣ detMap g u d z := R.det_dvd h.ok (R.sol_mem.mp hz)
  obtain ⟨w,hw⟩ := hdv
  refine ⟨⟨w,plane_mem.mpr ?_⟩,hw.symm⟩
  by_cases h0 : w = 0
  · exact Or.inl h0
  have ub : td (detMap g u d z) ≤ d+e :=
    (td_sub_le (z.1.1*u) (z.2.1*g)).trans (max_le
      ((td_mul_le _ _).trans (add_le_add (plane_succ.mp z.1.2) h.right))
      ((td_mul_le _ _).trans (add_le_add (plane_succ.mp z.2.2) h.left)))
  rw [hw,td_mul hn h0,hdeg] at ub
  right
  omega

theorem kernel_values {s : Finset ι} {e d : ℕ} (he : e ≤ d) {g u : Bi K}
    (h : R.Least s e g u) (z : Pairs K d)
    (hz : z ∈ R.solutions s d ⊓ LinearMap.ker (detMap g u d)) :
    ∃ a, pairMul he h.left h.right a = z := by
  obtain ⟨h1,h2⟩ := (Submodule.mem_inf.mp hz)
  change z.1.1*u-z.2.1*g = 0 at h2
  obtain ⟨w,hw,hv⟩ := R.minimal_multiple h (R.sol_mem.mp h1) (sub_eq_zero.mp h2)
  refine ⟨⟨w,plane_mem.mpr ?_⟩,Prod.ext (Subtype.ext hw.symm) (Subtype.ext hv.symm)⟩
  by_cases h0 : w = 0
  · exact Or.inl h0
  have fg := plane_succ.mp z.1.2
  have fu := plane_succ.mp z.2.2
  rw [hw,td_mul h0 h.gn] at fg
  rw [hv,td_mul h0 h.un] at fu
  have min := h.min (max (td g) (td u)) ⟨g,u,le_max_left _ _,le_max_right _ _,
    h.ok,Or.inl h.gn⟩
  right
  omega

theorem upper {s : Finset ι} {e d : ℕ} (hm : s.card = d+1) {g u : Bi K}
    (h : R.Least s e g u) : finrank K (R.solutions s d) ≤ tri (d+1-e) + tri e := by
  have he : e ≤ d := by have := h.deg; omega
  have ha := loss_bound (V:=Pairs K d) (W:=Bi K) (A:=plane K e)
    (R.solutions s d) (detMap g u d) (timesBi (∏ i ∈ s,R.L.eqn i) e)
    (R.det_values hm h)
  have hb := in_image_bound (K:=K) (V:=Pairs K d) (A:=plane K (d+1-e))
    _ (pairMul he h.left h.right)
    (R.kernel_values he h)
  rw [plane_rank] at ha hb
  omega

/-- The polynomial inequality for a minimal solution with degree below the number of lines. -/
theorem degree_bound (ok : R.Compatible) {s : Finset ι} {e : ℕ} {g u : Bi K}
    (h : R.Least s e g u) : e*(s.card-e) ≤ 2*∑ i ∈ s,R.h i := by
  have he := h.deg
  obtain ⟨d,hd⟩ : ∃ d,s.card=d+1 := ⟨s.card-1,by omega⟩
  have ha := R.upper hd h
  have hb := R.lower ok s d
  have spl := tri_split he.le
  rw [hd] at spl ⊢
  omega

end Data
end OddSecants
