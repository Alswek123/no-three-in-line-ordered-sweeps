import MaxWave

namespace MCap
open Finset
open scoped ComplexConjugate
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}

def hat (s : Finset ι) (v : ι → Plane p) (a : Plane p) : ℂ :=
  ∑ i ∈ s, wave a (v i)

@[simp] lemma hat_zero (s : Finset ι) (v : ι → Plane p) : hat s v 0 = s.card := by
  simp [hat]

lemma hat_sum (s : Finset ι) (v : ι → Plane p) :
    (∑ a, hat s v a) = (p:ℂ)^2 * (s.filter fun i => v i = 0).card := by
  unfold hat
  rw [sum_comm]
  simp only [orth,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

lemma hat_prod (s : Finset ι) (v : ι → Plane p) (t : Finset κ) (w : κ → Plane p)
    (a : Plane p) :
    hat (s ×ˢ t) (fun i => v i.1 + w i.2) a = hat s v a * hat t w a := by
  simp only [hat,sum_product,wave_add,sum_mul_sum]

def collisions (s : Finset ι) (v : ι → Plane p) :=
  (s ×ˢ s).filter fun i => v i.1 = v i.2

lemma parseval (s : Finset ι) (v : ι → Plane p) :
    (∑ a, ‖hat s v a‖^2) = (p:ℝ)^2 * (collisions s v).card := by
  have e := hat_sum (s ×ˢ s) (fun i => v i.1 + -v i.2)
  simp only [← sub_eq_add_neg,sub_eq_zero] at e
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul,Complex.ofReal_natCast,Complex.sq_norm,
    Complex.ofReal_pow]
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro a _
  simp only [hat,sum_product,sub_eq_add_neg,wave_add,wave_neg,← mul_sum,← sum_mul,← map_sum,
      Complex.mul_conj,Complex.sq_norm]

lemma parseval_inj (s : Finset ι) (v : ι → Plane p) (hv : Set.InjOn v s) :
    (∑ a, ‖hat s v a‖^2) = (p:ℝ)^2 * s.card := by
  classical
  have c : collisions s v = s.image (fun i => (i,i)) := by
    ext ⟨i,j⟩
    simp only [collisions,mem_filter,mem_product,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi,hj⟩,e⟩
      exact ⟨i,hi,rfl,hv hi hj e⟩
    · rintro ⟨k,hk,rfl,rfl⟩
      exact ⟨⟨hk,hk⟩,rfl⟩
  rw [parseval,c,card_image_of_injective _ (fun i j e => (Prod.mk.inj e).1)]

def pairSum (v : ι → Plane p) (i : ι × ι) : Plane p := v i.1 + v i.2

lemma fourth_moment (s : Finset ι) (v : ι → Plane p) :
    (∑ a, ‖hat s v a‖^4) = (p:ℝ)^2 * (collisions (s ×ˢ s) (pairSum v)).card := by
  rw [← parseval]
  apply sum_congr rfl
  intro a _
  unfold pairSum
  rw [hat_prod,norm_mul]
  ring

end
end MCap
