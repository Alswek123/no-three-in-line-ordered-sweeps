import OddPole

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

/-- Propagate the common order by dividing off the lines one after another. -/
theorem propagate (s : Finset ι) {a y : K} {u : Bi K}
    (same : ∀ i ∈ s,P.val i a = y)
    (root : ∀ i ∈ s,(X-C a)^s.card ∣ u.eval (P.L.line i))
    {b : K[X]} (hb : b.eval a = y) : (X-C a)^s.card ∣ u.eval b := by
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert i s hi ih =>
    have hz := root i (mem_insert_self ..)
    have hy := same i (mem_insert_self ..)
    rw [card_insert_of_not_mem hi,pow_succ'] at hz ⊢
    obtain ⟨v,hv⟩ := X_sub_C_dvd_sub_C_eval (a:=P.L.line i) (p:=u)
    have aux (c : K[X]) :
        u.eval c - u.eval (P.L.line i) = (c - P.L.line i)* v.eval c := by
      simpa using congrArg (eval c) hv
    have hr : ∀ j ∈ s, (X-C a)^s.card ∣ v.eval (P.L.line j) := by
      intro j hj
      have hj' := root j (mem_insert_of_mem hj)
      rw [card_insert_of_not_mem hi,pow_succ'] at hj'
      have hd := dvd_sub hj' hz
      rw [aux] at hd
      have ne : j ≠ i := by rintro rfl;exact hi hj
      have hji : (P.L.line j - P.L.line i).eval a = 0 := by
        rw [eval_sub]
        exact sub_eq_zero.mpr ((same j (mem_insert_of_mem hj)).trans hy.symm)
      obtain ⟨c,hc,hf⟩ := Graphs.factor_linear (P.L.sep ne) hji
      rw [hf,mul_comm (C c),mul_assoc,
        mul_dvd_mul_iff_left (X_sub_C_ne_zero _),
        (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).dvd_mul_left] at hd
      exact hd
    have hl : X-C a ∣ b-P.L.line i := by
      rw [dvd_iff_isRoot,IsRoot.def,eval_sub]
      exact sub_eq_zero.mpr (hb.trans hy.symm)
    have hw := mul_dvd_mul hl (ih (fun j hj => same j (mem_insert_of_mem hj)) hr)
    rw [← aux] at hw
    simpa only [sub_add_cancel] using dvd_add hw hz

theorem eval_same {b c : K[X]} {a : K} (h : b.eval a = c.eval a) (g : Bi K) :
    (g.eval b).eval a = (g.eval c).eval a := by
  obtain ⟨w,hw⟩ := X_sub_C_dvd_sub_C_eval (a:=b) (p:=g)
  have := congrArg (fun f : Bi K => (f.eval c).eval a) hw
  simp [h] at this
  exact (sub_eq_zero.mp this).symm

/-- Ordinary crossings give a sign in the unsquared ratios, hence equality in the equations. -/
theorem ordinary_fit {i j : ι} (ne : i ≠ j) {a : K} (ha : a ∈ P.A)
    (h : P.val i a = P.val j a) (s : (P.linesAt a (P.val i a)).card = 2)
    {g u : Bi K} (ok : P.data.err j g u = 0) : (P.data.err i g u).eval a = 0 := by
  have hd := P.ordinary_D ne.symm ha h.symm (by rw [← h]; exact s)
  have e := congrArg (eval a) ok
  simp only [Data.err, data,eval_sub,eval_mul,eval_pow,eval_zero] at e ⊢
  have hu := eval_same (show (P.L.line i).eval a = (P.L.line j).eval a from h) u
  have hg := eval_same (show (P.L.line i).eval a = (P.L.line j).eval a from h) g
  rw [hu,hg]
  have w := P.sign ne h s
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [mul_zero]
  linear_combination ((P.D i).eval a)^2 * e +
    (u.eval (P.L.line j)).eval a *
      ((P.T i).eval a*(P.D j).eval a - (P.T j).eval a*(P.D i).eval a) * w

def bunch (s : Finset ι) (i : ι) (a : K) :=
  s.filter fun j => P.val i a = P.val j a

theorem bunch_le (s : Finset ι) {i : ι} (hi : i ∉ s) (a : K) :
    (P.bunch s i a).card+1 ≤ (P.linesAt a (P.val i a)).card := by
  have h : insert i (P.bunch s i a) ⊆ P.linesAt a (P.val i a) := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hh
    · exact P.at_mem.mpr rfl
    exact P.at_mem.mpr (mem_filter.mp hh).2.symm
  have hn : i ∉ P.bunch s i a := by simp [bunch,hi]
  simpa [hn] using card_le_card h

theorem bunch_mult (s : Finset ι) {i : ι} (hi : i ∉ s) {a : K} (ha : a ∈ P.A)
    {g u : Bi K} (ok : P.data.fit s g u) :
    (X-C a)^(P.bunch s i a).card ∣ P.data.err i g u := by
  have hc := P.bunch_le s hi a
  have bpos : (P.bunch s i a).card = 0 ∨ (P.bunch s i a).Nonempty :=
    or_iff_not_imp_left.mpr (fun h => card_pos.mp (Nat.pos_of_ne_zero h))
  rcases bpos with he|hne
  · simp [he]
  have hb := card_pos.mpr hne
  by_cases h2 : (P.linesAt a (P.val i a)).card = 2
  · obtain ⟨j,hj⟩ := hne
    obtain ⟨js,hj⟩ := mem_filter.mp hj
    rw [show (P.bunch s i a).card = 1 by omega,pow_one,dvd_iff_isRoot]
    exact P.ordinary_fit (by rintro rfl;exact hi js) ha hj h2 (ok j js)
  have hs : 3 ≤ (P.linesAt a (P.val i a)).card := by omega
  have hd : (X-C a)^(P.bunch s i a).card ∣ (P.D i)^2 := by
    apply dvd_trans _ (pow_dvd_pow_of_dvd (P.D_order ha i (by omega)) 2)
    rw [← pow_mul]
    apply pow_dvd_pow
    omega
  apply dvd_sub _ (dvd_mul_of_dvd_left hd (g.eval (P.L.line i)))
  apply dvd_mul_of_dvd_right
  apply P.propagate _ (y:=P.val i a) _ _ rfl
  · exact fun j hj => (mem_filter.mp hj).2.symm
  intro j hj
  obtain ⟨js,eq⟩ := mem_filter.mp hj
  rw [eq] at hs hc
  exact dvd_trans (pow_dvd_pow _ (by omega)) (P.pole ha (i:=j) (by omega) (ok j js))

end Pencil
end OddSecants
