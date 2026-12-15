import LargeDrop

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} (L : Graphs ι K) {p : Bi K} {x : K} {s : Finset ι}

theorem y_degree (p : Bi K) : p.natDegree ≤ td p := by
  by_cases e : p = 0
  · simp [e]
  exact (Nat.le_add_left ..).trans (td_bound le_rfl p.natDegree
    (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr e))

theorem vertical_div (hi : Function.Injective (fun i => (L.line i).eval x))
    (hp : td p < s.card) (he : ∀ i ∈ s,X-C x ∣ p.eval (L.line i)) : C (X-C x) ∣ p := by
  have h : p.map (evalRingHom x) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (s.image (fun i => (L.line i).eval x))
    · intro y hy
      obtain ⟨i,hs,rfl⟩ := mem_image.mp hy
      rw [valmap,← on_path (b:=L.line i) (z:=(x,(L.line i).eval x)) rfl]
      exact dvd_iff_isRoot.mp (he i hs)
    rw [card_image_of_injective _ hi]
    exact (natDegree_map_le.trans (y_degree p)).trans_lt hp
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have d := congrArg (fun f => f.coeff i) h
  simp only [coeff_map,coeff_zero] at d
  exact dvd_iff_isRoot.mpr d

theorem vertical_strip (B : Finset K)
    (hi : ∀ x ∈ B,Function.Injective (fun i => (L.line i).eval x))
    (hp : td p < s.card) (he : ∀ i ∈ s, sepPoly B ∣ p.eval (L.line i)) :
    C (sepPoly B) ∣ p := by
  induction B using Finset.induction_on generalizing p with
  | empty => simp [sepPoly]
  | @insert x B hx ih =>
    by_cases e : p = 0
    · rw [e];exact dvd_zero _
    have hv : sepPoly (insert x B) = (X-C x)*sepPoly B := prod_insert hx
    simp only [hv] at he
    obtain ⟨v,ev⟩ := vertical_div L (hi x (mem_insert_self ..)) hp
      (fun i h => (dvd_mul_right ..).trans (he i h))
    rw [ev,hv,map_mul]
    apply mul_dvd_mul (dvd_refl _)
    have hvd : td v < s.card :=
      (degree_dvd (show v ∣ p by rw [ev];exact dvd_mul_left ..) e).trans_lt hp
    apply ih (fun y hy => hi y (mem_insert_of_mem hy)) hvd
    intro i h
    have d := he i h
    rwa [ev,eval_mul,eval_C,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at d

theorem vertical_square (B : Finset K)
    (hi : ∀ x ∈ B,Function.Injective (fun i => (L.line i).eval x))
    (hp : td p < s.card) (he : ∀ i ∈ s, (sepPoly B)^2 ∣ p.eval (L.line i)) :
    C (sepPoly B)^2 ∣ p := by
  by_cases e : p = 0
  · rw [e];exact dvd_zero _
  simp only [sq] at he ⊢
  obtain ⟨v,ev⟩ := vertical_strip L B hi hp
    (fun i h => (dvd_mul_right ..).trans (he i h))
  rw [ev]
  apply mul_dvd_mul (dvd_refl _)
  have hvd : td v < s.card :=
    (degree_dvd (show v ∣ p by rw [ev];exact dvd_mul_left ..) e).trans_lt hp
  apply vertical_strip L B hi hvd
  intro i h
  have d := he i h
  rwa [ev,eval_mul,eval_C,mul_dvd_mul_iff_left (sep_ne _)] at d

end Larger

end OddSecants
