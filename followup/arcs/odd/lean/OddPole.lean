import OddPencil

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

/-- Every incident line except i contributes at least one linear factor. -/
theorem H_order (i : ι) (a : K) :
    (X-C a)^((P.linesAt a (P.val i a)).card-1) ∣ P.H i := by
  let B := P.linesAt a (P.val i a)
  have h : i ∈ B := P.at_mem.mpr rfl
  let f := fun j => P.L.line i - P.L.line j
  let z := fun j => P.val j a = P.val i a
  have e : (univ.erase i).filter z = B.erase i := filter_erase ..
  change (X-C a)^(B.card-1) ∣ ∏ j ∈ univ.erase i,f j
  rw [← prod_filter_mul_prod_filter_not _ z f,e,← card_erase_of_mem h,← prod_const]
  apply dvd_mul_of_dvd_left
  refine prod_dvd_prod_of_dvd _ _ ?_
  intro j hj
  rw [dvd_iff_isRoot,IsRoot.def]
  change (P.L.line i - P.L.line j).eval a = 0
  rw [eval_sub]
  exact sub_eq_zero.mpr (P.at_mem.mp (mem_erase.mp hj).2).symm

theorem D_order {a : K} (ha : a ∈ P.A) (i : ι)
    (hs : 2 ≤ (P.linesAt a (P.val i a)).card) :
    (X-C a)^((P.linesAt a (P.val i a)).card-2) ∣ P.D i := by
  have h := dvd_mul_of_dvd_left (P.H_order i a) (P.T i)
  rw [P.identity,sep_pop ha,
    show (P.linesAt a (P.val i a)).card-1 = (P.linesAt a (P.val i a)).card-2+1 by omega,
    pow_succ',mul_assoc, mul_dvd_mul_iff_left (X_sub_C_ne_zero a)] at h
  have z : IsCoprime (X-C a) (sepPoly (P.A.erase a)) :=
    root_coprime ((sep_eval _ _).mpr (by simp))
  exact z.pow_left.dvd_of_dvd_mul_left h

theorem pole {a : K} (ha : a ∈ P.A) {i : ι}
    (hs : 2 ≤ (P.linesAt a (P.val i a)).card)
    {g u : Bi K} (h : P.data.err i g u = 0) :
    (X-C a)^(2*((P.linesAt a (P.val i a)).card-2)) ∣ u.eval (P.L.line i) := by
  have t := root_coprime (P.T_good ha hs)
  apply (IsCoprime.pow t).dvd_of_dvd_mul_left (y:=(P.T i)^2)
  change (P.T i)^2 * u.eval (P.L.line i) - (P.D i)^2 * g.eval (P.L.line i) = 0 at h
  rw [sub_eq_zero.mp h,mul_comm 2,pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (P.D_order ha i hs) _) _

def rest (i j : ι) := ∏ k ∈ (univ.erase i).erase j,(P.L.line i - P.L.line k)

theorem H_pop {i j : ι} (ne : i ≠ j) :
    P.H i = (P.L.line i - P.L.line j) * P.rest i j := by
  exact (mul_prod_erase (univ.erase i) (fun k => (P.L.line i - P.L.line k))
    (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)).symm

theorem rest_eq {i j : ι} {a : K} (h : P.val i a = P.val j a) :
    (P.rest i j).eval a = (P.rest j i).eval a := by
  have he : (univ.erase i).erase j = (univ.erase j).erase i := by
    ext k
    simp [and_comm]
  unfold rest
  unfold val at h
  simp [eval_prod,he,h]

theorem ordinary_other {i j k : ι} (ne : i ≠ j) {a : K}
    (h : P.val i a = P.val j a) (s : (P.linesAt a (P.val i a)).card = 2)
    (hi : k ≠ i) (hj : k ≠ j) : P.val i a ≠ P.val k a := by
  intro hk
  have hsub : ({i,j,k} : Finset ι) ⊆ P.linesAt a (P.val i a) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rw [P.at_mem]
    rcases hz with rfl|rfl|rfl <;> simp_all
  have h3 : ({i,j,k} : Finset ι).card = 3 := by
    simp [ne,hi.symm,hj.symm]
  have := card_le_card hsub
  omega

theorem rest_ne {i j : ι} (ne : i ≠ j) {a : K}
    (h : P.val i a = P.val j a) (s : (P.linesAt a (P.val i a)).card = 2) :
    (P.rest i j).eval a ≠ 0 := by
  rw [rest,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro k hk
  rw [eval_sub]
  exact sub_ne_zero.mpr (P.ordinary_other ne h s
    (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1)

theorem ordinary_D {i j : ι} (ne : i ≠ j) {a : K} (ha : a ∈ P.A)
    (h : P.val i a = P.val j a) (s : (P.linesAt a (P.val i a)).card = 2) :
    (P.D i).eval a ≠ 0 := by
  obtain ⟨c,hc,hf⟩ := Graphs.factor_linear (P.L.sep ne) (a:=a)
    (by rw [eval_sub]; exact sub_eq_zero.mpr h)
  have ee := P.identity i
  rw [P.H_pop ne,hf,sep_pop ha,mul_comm (C c),mul_assoc,mul_assoc,mul_assoc] at ee
  have hh := congrArg (eval a) (mul_left_cancel₀ (X_sub_C_ne_zero a) ee)
  simp only [eval_mul,eval_C] at hh
  have ht := P.T_good ha (P.two ne h)
  have hr := P.rest_ne ne h s
  intro hd
  simp [hd,hc,ht,hr] at hh

theorem sign {i j : ι} (ne : i ≠ j) {a : K}
    (h : P.val i a = P.val j a) (s : (P.linesAt a (P.val i a)).card = 2) :
    (P.T i).eval a * (P.D j).eval a = -((P.T j).eval a * (P.D i).eval a) := by
  have e : P.H i * P.T i * P.D j = P.H j * P.T j * P.D i := by
    rw [P.identity,P.identity];ring
  rw [P.H_pop ne,P.H_pop ne.symm,← neg_sub (P.L.line i),
    neg_mul,neg_mul,neg_mul,mul_assoc,mul_assoc,
    mul_assoc (P.L.line i - P.L.line j) (P.rest j i),
    mul_assoc (P.L.line i - P.L.line j) _ (P.D i), ← mul_neg] at e
  have ht := congrArg (eval a)
    (mul_left_cancel₀ (sub_ne_zero.mpr (P.L.different ne)) e)
  simp only [eval_mul,eval_neg,← P.rest_eq h] at ht
  apply mul_left_cancel₀ (P.rest_ne ne h s)
  linear_combination ht

end Pencil
end OddSecants
