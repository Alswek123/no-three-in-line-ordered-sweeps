import OddQuadratic
import OddReduction

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

theorem cancel_square {d r g : K[X]} (hd : d ≠ 0) (e : r^2=d^2*g) :
    ∃ w,r=d*w ∧ g=w^2 := by
  obtain ⟨a,b,z,hr,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors d hd r
  have zn : z ≠ 0 := left_ne_zero_of_mul (ha.symm ▸ hd : z*a ≠ 0)
  have rel : a^2*g = b^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 zn)
    rw [← mul_pow, ← mul_assoc,← mul_pow,ha,hb,e]
  have dv : a ∣ b*b := ⟨a*g,by rw [← pow_two,← rel];ring⟩
  have hu := hr (dvd_refl a) (hr.dvd_of_dvd_mul_left dv)
  have dd : d ∣ r := by
    rw [← ha,← hb]
    exact mul_dvd_mul_left z hu.dvd
  obtain ⟨w,hw⟩ := dd
  rw [hw,mul_pow] at e
  exact ⟨w,hw,(mul_left_cancel₀ (pow_ne_zero 2 hd) e).symm⟩

theorem deg_one_vanish {p : K[X]} {a : K} (h : p.natDegree ≤ 1)
    (dv : (X-C a)^2 ∣ p) : p = 0 := by
  by_contra hn
  have := natDegree_le_of_dvd dv hn
  rw [natDegree_pow,natDegree_X_sub_C] at this
  omega

theorem touch_eq_sq (ht : (2:K) ≠ 0) {p q : K[X]} {a : K}
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1)
    (hn : p.eval a ≠ 0) (hh : (X-C a)^2 ∣ p^2-q^2) : p^2=q^2 := by
  rw [sq_sub_sq] at hh
  by_cases h : (p+q).eval a = 0
  · have n : (p-q).eval a ≠ 0 := by
      intro e
      rw [eval_add] at h
      rw [eval_sub] at e
      exact mul_ne_zero ht hn (by linear_combination h+e)
    have hv := deg_one_vanish ((natDegree_add_le p q).trans (max_le hp hq))
      ((root_coprime n).pow_left.dvd_of_dvd_mul_right hh)
    apply sub_eq_zero.mp
    rw [sq_sub_sq,hv,zero_mul]
  have hv := deg_one_vanish ((natDegree_sub_le p q).trans (max_le hp hq))
    ((root_coprime h).pow_left.dvd_of_dvd_mul_left hh)
  rw [sub_eq_zero.mp hv]

/-- Extend linear forms prescribed on two nonparallel lines. -/
theorem interpolate_two {l m p q : K[X]} {a : K} (hl : l.natDegree ≤ 1)
    (hne : (m-l).natDegree = 1) (he : l.eval a = m.eval a)
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) (ha : p.eval a = q.eval a) :
    ∃ f : Bi K, td f ≤ 1 ∧ f.eval l = p ∧ f.eval m = q := by
  have hz : (X-C a)^1 ∣ q-p := by
    rw [pow_one,dvd_iff_isRoot, IsRoot.def, eval_sub,ha,sub_self]
  obtain ⟨r,hr⟩ := line_power ((natDegree_sub_le q p).trans (max_le hq hp)) hz
  obtain ⟨c,hc,hd⟩ := Graphs.factor_linear hne (a:=a) (by rw [eval_sub,he,sub_self])
  let f : Bi K := C p + cc (r/c)*(X-C l)
  have hdeg : td f ≤ 1 := by
    apply (td_add_le _ _).trans
    apply max_le
    · simpa
    apply (td_mul_le _ _).trans
    rw [ccdeg,zero_add]
    exact (td_sub_le _ _).trans (by simpa)
  refine ⟨f,hdeg,by simp [f],?_⟩
  have hh : C (r/c) * C c = C r := by rw [← map_mul,div_mul_cancel₀ _ hc]
  simp only [f,cc,eval_add,eval_mul,eval_C,eval_sub,eval_X]
  rw [hd,← mul_assoc,hh]
  rw [pow_one] at hr
  rw [← hr]
  abel

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

theorem two_propagate {z : K × K} {i j : ι} (ne : i ≠ j)
    (hi : i ∈ P.through z) (hj : j ∈ P.through z) {p : Bi K}
    (ri : (X-C z.1)^2 ∣ p.eval (P.L.line i))
    (rj : (X-C z.1)^2 ∣ p.eval (P.L.line j)) :
    Twice p z := by
  intro l hl
  have cc : ({i,j} : Finset ι).card = 2 := by simp [ne]
  rw [← cc]
  apply P.propagate _ (y:=z.2) _ _ hl
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact P.through_iff.mp hi
    · exact P.through_iff.mp hj
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rw [cc]
    rcases hk with rfl|rfl
    · exact ri
    · exact rj

theorem triple_square (ht : (2:K) ≠ 0) {z : K × K} {p : Bi K} (hd : td p ≤ 2)
    (h3 : 3 ≤ P.wt z)
    (h : ∀ i ∈ P.through z,∃ w : K[X], w.natDegree ≤ 1 ∧ w.eval z.1 ≠ 0 ∧
      p.eval (P.L.line i) = w^2) :
    ∃ f : Bi K,td f ≤ 1 ∧ p=f^2 := by
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < P.wt z by omega)
  obtain ⟨r,hr,nr,er⟩ := h i hi
  obtain ⟨s,hs,ns,es⟩ := h j hj
  have eq : (P.L.line i).eval z.1 = (P.L.line j).eval z.1 :=
    (P.through_iff.mp hi).trans (P.through_iff.mp hj).symm
  have ee := eval_same eq p
  rw [er,es,eval_pow,eval_pow] at ee
  obtain ⟨v,hv,ev,ev'⟩ : ∃ v : K[X],v.natDegree ≤ 1 ∧ r.eval z.1 = v.eval z.1 ∧
      p.eval (P.L.line j) = v^2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ee with e|e
    · exact ⟨s,hs,e,es⟩
    exact ⟨-s,by simpa,by simpa,by simpa⟩
  obtain ⟨f,hf,fi,fj⟩ := interpolate_two (P.L.small i) (P.L.sep ij.symm) eq hr hv ev
  have h2 : Twice (p-f^2) z :=
    P.two_propagate ij hi hj (by simp [fi,er]) (by simp [fj,ev'])
  refine ⟨f,hf,sub_eq_zero.mp ?_⟩
  apply P.L.small_zero (P.through z)
  · intro k hk
    obtain ⟨w,hw,nw,ew⟩ := h k hk
    have hh := h2 (P.L.line k) (P.through_iff.mp hk)
    rw [eval_sub,eval_pow,ew] at hh ⊢
    exact sub_eq_zero.mpr (touch_eq_sq ht hw ((td_eval (P.L.small k)).trans hf) nw hh)
  have hdeg : td (f^2) ≤ 2 := by
    rw [pow_two]
    exact (td_mul_le _ _).trans (by omega)
  exact lt_of_le_of_lt ((td_sub_le _ _).trans (max_le hd hdeg)) h3

end Pencil
end OddSecants
