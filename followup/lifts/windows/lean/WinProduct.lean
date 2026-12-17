import WinFactors

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Products of weighted tests may depend on the same variables and repeat.
All bounds concern the original form as a reference. -/
variable {E V : Type*} [DecidableEq V] {D : ℕ} {A : E → Finset V} {s : E → ℝ}

def word : List (Oper V) → Oper V
  | [] => LinearMap.id
  | P :: L => (word L).comp P

variable {k d : ℕ} {W : Kernel V} {L : List (Oper V)} {R t : ℝ}

theorem word_safe (hp : ∀ P ∈ L, Safe A s k P) :
    Safe A s (L.length * k) (word L) := by
  induction L with
  | nil => exact Safe.id _ _ _
  | cons P L ih =>
    have hu := ih fun Q hq => hp Q (List.mem_cons_of_mem _ hq)
    simp only [word,List.length_cons, Nat.add_mul, one_mul]
    exact Safe.comp hu (hp P (List.mem_cons_self ..))

theorem lower_product (g : Kernel V →ₗ[ℝ] ℝ) (hg : ∀ U, OK A s d U → 0 ≤ g U)
    (hw : OK A s (d+L.length*k) W) (ht : 0 ≤ t)
    (hp : ∀ P ∈ L, Safe A s k (P - t • (LinearMap.id : Oper V))) :
    t^L.length * g W ≤ g (word L W) := by
  induction L generalizing W with
  | nil => simp [word]
  | cons P L ih =>
    have h1 := hp P (List.mem_cons_self ..)
    have h2 := fun Q hq => hp Q (List.mem_cons_of_mem P hq)
    simp only [List.length_cons, Nat.add_mul, one_mul, ← add_assoc] at hw
    have h0 := ih (W:=W) (hw.lower (by omega)) h2
    have hneg := ih (W:=(P - t • (LinearMap.id : Oper V)) W) (h1 hw) h2
    have hnon := hg _ ((h1 hw).lower (by omega))
    have h3 := le_trans (mul_nonneg (pow_nonneg ht _) hnon) hneg
    simp only [LinearMap.sub_apply, LinearMap.smul_apply,LinearMap.id_apply,
      map_sub,map_smul, smul_eq_mul, sub_nonneg] at h3
    simp only [List.length_cons,word,LinearMap.comp_apply,pow_succ',mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left h0 ht) h3

theorem absolute_product (g : Kernel V →ₗ[ℝ] ℝ) (hg : ∀ U, OK A s d U → 0 ≤ g U)
    (hw : OK A s (d+L.length*k) W)
    (hp : ∀ P ∈ L, Safe A s k (R • (LinearMap.id : Oper V) + P) ∧
                     Safe A s k (R • (LinearMap.id : Oper V) - P)) :
    |g (word L W)| ≤ R^L.length * g W := by
  induction L generalizing W with
  | nil =>
    have h0 : OK A s d W := by simpa using hw
    simp [word, abs_of_nonneg (hg W h0)]
  | cons P L ih =>
    obtain ⟨hp1,hp2⟩ := hp P (List.mem_cons_self ..)
    have h2 := fun Q hq => hp Q (List.mem_cons_of_mem P hq)
    simp only [List.length_cons,Nat.add_mul,one_mul,← add_assoc] at hw
    have ha := abs_le.mp (ih (hp1 hw) h2)
    have hb := abs_le.mp (ih (hp2 hw) h2)
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.id_apply,map_add,map_sub,map_smul, smul_eq_mul] at ha hb
    simp only [List.length_cons,word,LinearMap.comp_apply,pow_succ]
    rw [abs_le]
    constructor
    · linarith
    · linarith

theorem word_psd (h : DenseFree A D) (ha : ∀ i, (A i).card = 3)
    (hs : ∀ i, s i*s i = 1) (hd : 0 < D)
    (hp : ∀ P ∈ L, Safe A s k P) (hc : d+L.length*k ≤ D)
    {I : Type} (T : Finset I) (X : I → Finset V) (c : I → ℝ)
    (hx : ∀ i ∈ T, (X i).card ≤ d) :
    0 ≤ form T X c (word L (mom A D s)) := by
  have h0 := init (expanding ha h) hs hd
  have h1 := word_safe hp (h0.lower hc)
  exact h1.pos T X c hx

end Bundles
end Reveal
