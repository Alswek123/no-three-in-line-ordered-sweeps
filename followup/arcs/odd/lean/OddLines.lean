import OddDegree

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {ι : Type*}

/-- Graphs of lines with different slopes. -/
structure Graphs (ι K : Type*) [Field K] where
  line : ι → K[X]
  small : ∀ i, (line i).natDegree ≤ 1
  sep : ∀ {i j}, i ≠ j → (line i - line j).natDegree = 1

namespace Graphs
variable (L : Graphs ι K)

def eqn (i : ι) : Bi K := X - C (L.line i)

theorem different {i j} (hi : i ≠ j) : L.line i ≠ L.line j := by
  intro h
  have := L.sep hi
  simp [h] at this

theorem eqn_ne (i : ι) : L.eqn i ≠ 0 := X_sub_C_ne_zero (L.line i)

theorem eqn_deg (i : ι) : td (L.eqn i) = 1 := by
  apply le_antisymm
  · exact (td_sub_le _ _).trans (by simpa using L.small i)
  · by_contra! h
    have w := td_le.mp (show td (L.eqn i) ≤ 0 by omega) 1 0 (by decide)
    simp [eqn] at w

@[simp] theorem eqn_eval (i j : ι) :
    (L.eqn i).eval (L.line j) = L.line j - L.line i := by simp [eqn]

theorem prod_deg (s : Finset ι) : td (∏ i ∈ s,L.eqn i) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [td]
  | @insert i s hi ih =>
    rw [prod_insert hi,td_mul (L.eqn_ne _) (prod_ne_zero_iff.mpr (fun j _ => L.eqn_ne j)),
      L.eqn_deg,ih,card_insert_of_not_mem hi,add_comm]

theorem prod_dvd (s : Finset ι) {p : Bi K} (hp : ∀ i ∈ s,p.eval (L.line i) = 0) :
    (∏ i ∈ s,L.eqn i) ∣ p := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    have h0 : L.eqn i ∣ p := dvd_iff_isRoot.mpr (hp i (mem_insert_self ..))
    obtain ⟨q,rfl⟩ := h0
    rw [prod_insert hi]
    apply mul_dvd_mul_left
    apply ih
    intro j hj
    have a := hp j (mem_insert_of_mem hj)
    rw [eval_mul,eqn_eval] at a
    exact (mul_eq_zero.mp a).resolve_left
      (sub_ne_zero.mpr (L.different (by rintro rfl;exact hi hj)))

theorem small_zero (s : Finset ι) {p : Bi K} (hp : ∀ i ∈ s,p.eval (L.line i) = 0)
    (hd : td p < s.card) : p = 0 := by
  obtain ⟨f,hf⟩ := L.prod_dvd s hp
  by_cases h : f = 0
  · simpa [h] using hf
  rw [hf, td_mul (prod_ne_zero_iff.mpr (fun j _ => L.eqn_ne j)) h,L.prod_deg] at hd
  omega

theorem res_nonzero (s : Finset ι) (i : ι) (hi : i ∉ s) :
    (∏ j ∈ s,(L.line i - L.line j)) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (L.different (by rintro rfl; exact hi hj))

theorem res_deg (s : Finset ι) (i : ι) (hi : i ∉ s) :
    (∏ j ∈ s,(L.line i - L.line j)).natDegree = s.card := by
  rw [natDegree_prod _ _ (prod_ne_zero_iff.mp (L.res_nonzero s i hi))]
  exact (sum_congr rfl (g:=fun _ => 1) fun j hj =>
    L.sep (by rintro rfl;exact hi hj)).trans (by simp)

lemma factor_linear {f : K[X]} (h : f.natDegree = 1) {a : K} (hv : f.eval a = 0) :
    ∃ c : K, c ≠ 0 ∧ f = C c * (X - C a) := by
  obtain ⟨c,hc,b,hp⟩ := natDegree_eq_one.mp h
  subst f
  simp only [eval_add,eval_mul,eval_C,eval_X] at hv
  refine ⟨c,hc,?_⟩
  have : b = -(c*a) := by linear_combination hv
  rw [this,map_neg,map_mul]
  ring

lemma root_unique {i j : ι} (h : i ≠ j) {a b : K}
    (ha : (L.line i).eval a = (L.line j).eval a)
    (hb : (L.line i).eval b = (L.line j).eval b) : a=b := by
  obtain ⟨c,hc,he⟩ := factor_linear (L.sep h) (a:=a) (by simp [ha])
  have hx : (L.line i - L.line j).eval b = 0 := by simp [hb]
  rw [he] at hx
  simpa [hc,sub_eq_zero,eq_comm] using hx

end Graphs
end OddSecants
