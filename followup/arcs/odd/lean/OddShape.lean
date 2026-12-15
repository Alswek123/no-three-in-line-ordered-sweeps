import OddSquare

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

theorem unique_linear_root {p : K[X]} {a b : K} (d : p.natDegree ≤ 1)
    (n : p ≠ 0) (ha : p.eval a = 0) (hb : p.eval b = 0) : a=b := by
  have h : (X-C a)^1 ∣ p := by rw [pow_one]; exact dvd_iff_isRoot.mpr ha
  obtain ⟨c,hc⟩ := line_power d h
  have hn : c ≠ 0 := by
    rintro rfl
    simp [hc] at n
  rw [hc,pow_one,eval_mul,eval_C,eval_sub,eval_C,eval_X] at hb
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hn)).symm

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

theorem twice_rich {g u : Bi K} (h : P.Small g u) {z : K × K} (hz : z ∈ P.rich) :
    Twice u z := by
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < P.wt z by rw [h.triples z hz];decide)
  apply P.two_propagate ij hi hj
  · simpa only [h.triples z hz] using P.through_pole h.fits hz hi
  · simpa only [h.triples z hz] using P.through_pole h.fits hz hj

def hits (v : Bi K) : Prop := ∀ z ∈ P.rich, (v.eval (C z.2)).eval z.1 = 0

theorem scaled_hits {g u v : Bi K} {l : K} (h : P.Small g u) (e : cc l * u = v^2) :
    P.hits v := by
  intro z hz
  have hv := P.twice_rich h hz (C z.2) eval_C
  obtain ⟨w,hw⟩ := hv
  have he := congrArg (fun f : Bi K => (f.eval (C z.2)).eval z.1) e
  simp [hw,cc] at he
  exact sq_eq_zero_iff.mp he.symm

theorem hits_on {v : Bi K} (h : P.hits v) {z : K × K} (hz : z ∈ P.rich)
    {i : ι} (hi : i ∈ P.through z) : (v.eval (P.L.line i)).eval z.1 = 0 :=
  (eval_same (show (P.L.line i).eval z.1 = (C z.2).eval z.1 by
    rw [eval_C]; exact P.through_iff.mp hi) v).trans (h z hz)

theorem hits_nonzero {g u v : Bi K} (h : P.Small g u) (hv : td v ≤ 1) (vn : v ≠ 0)
    (hits : P.hits v) (i : ι) : v.eval (P.L.line i) ≠ 0 := by
  intro ev
  have hd : P.L.eqn i ∣ v := dvd_iff_isRoot.mpr ev
  obtain ⟨w,hw⟩ := hd
  have wn := right_ne_zero_of_mul (hw ▸ vn : P.L.eqn i*w ≠ 0)
  have tdw : td w = 0 := by
    rw [hw,td_mul (P.L.eqn_ne i) wn,P.L.eqn_deg] at hv
    omega
  obtain ⟨c,hc⟩ : ∃ c : K, w=cc c := ⟨_,const_td tdw⟩
  have cn : c ≠ 0 := by rintro rfl; simp [hc,cc] at wn
  apply h.separate i
  intro z hz
  have eq := hits z hz
  simp only [hw,hc,cc,Graphs.eqn,eval_mul,eval_sub,eval_X,eval_C] at eq
  exact P.through_iff.mpr (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right cn)).symm

structure LinearZeros (v : Bi K) : Prop where
  deg : td v ≤ 1
  zero : P.hits v
  notline : ∀ i, v.eval (P.L.line i) ≠ 0

theorem make_linear (ht : (2:K) ≠ 0) {g u : Bi K} (h : P.Small g u) :
    ∃ p v,td p ≤ 2 ∧ P.LinearZeros v ∧ P.data.fit univ p (v^2) := by
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp (by have := h.many;omega : 1 < P.rich.card)
  obtain ⟨l,ln,v,hv,he⟩ := scaled_square ht h.udeg h.un (P.twice_rich h hz)
    (P.twice_rich h hw) ne.symm
  have vn : v ≠ 0 := by
    intro eq
    have n : cc l ≠ 0 := by simp [cc,ln]
    rw [eq,zero_pow (by decide : 2≠0)] at he
    exact mul_ne_zero n h.un he
  have hh := P.scaled_hits h he
  refine ⟨cc l * g,v,(td_mul_le _ _).trans (by simpa using h.gdeg),
    ⟨hv,hh,P.hits_nonzero h hv vn hh⟩,?_⟩
  intro i hi
  rw [← he,P.data.err_mul,h.fits i hi,mul_zero]

theorem linear_root {v : Bi K} (h : P.LinearZeros v) {z : K × K} (hz : z ∈ P.rich)
    {i : ι} (hi : i ∈ P.through z) {a : K} (ha : (v.eval (P.L.line i)).eval a = 0) :
    a=z.1 := unique_linear_root ((td_eval (P.L.small i)).trans h.deg)
      (h.notline i) ha (P.hits_on h.zero hz hi)

theorem one_place {v : Bi K} (h : P.LinearZeros v) {z w : K × K}
    (hz : z ∈ P.rich) (hw : w ∈ P.rich) {i : ι} (hi : i ∈ P.through z)
    (hj : i ∈ P.through w) : z=w := by
  have e := P.linear_root h hw hj (P.hits_on h.zero hz hi)
  exact Prod.ext e ((P.through_iff.mp hi).symm.trans
    ((congrArg (P.val i) e).trans (P.through_iff.mp hj)))

theorem root_on_line {p v : Bi K} (hp : td p ≤ 2) (hv : P.LinearZeros v)
    (fit : P.data.fit univ p (v^2)) {z : K × K} (hz : z ∈ P.rich)
    (i : ι) (hi : i ∈ P.through z) :
    ∃ w : K[X], w.natDegree ≤ 1 ∧ w.eval z.1 ≠ 0 ∧ p.eval (P.L.line i) = w^2 := by
  have hs := P.mem_rich.mp hz
  have hm : 3 ≤ (P.linesAt z.1 (P.val i z.1)).card := by
    rw [P.through_iff.mp hi];exact hs.2
  have e := fit i (mem_univ i)
  simp only [Data.err,data,eval_pow,sub_eq_zero,← mul_pow] at e
  obtain ⟨w,he,hw⟩ := cancel_square (P.D_ne i) e
  have wd : w.natDegree ≤ 1 := by
    have h := (td_eval (P.L.small i)).trans hp
    rw [hw,natDegree_pow] at h
    omega
  refine ⟨w,wd,?_,hw⟩
  intro ww
  have hd : X-C z.1 ∣ P.D i :=
    dvd_trans (dvd_pow_self _ (by omega)) (P.D_order hs.1 i (by omega))
  have dv : (X-C z.1)^2 ∣ P.T i * v.eval (P.L.line i) := by
    rw [he,pow_two]
    exact mul_dvd_mul hd (dvd_iff_isRoot.mpr ww)
  have hc := root_coprime (P.T_good hs.1 (show 2 ≤ (P.linesAt z.1 (P.val i z.1)).card by omega))
  exact hv.notline i (deg_one_vanish ((td_eval (P.L.small i)).trans hv.deg)
    (hc.pow_left.dvd_of_dvd_mul_left dv))

end Pencil
end OddSecants
