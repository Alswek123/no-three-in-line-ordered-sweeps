import OddShape

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

theorem opposite {a b d e f v s t : K} (ha : a ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (hv : v ≠ 0) (cross : a*e = -(b*d)) (x : a*v = s*d*f)
    (y : b*v = t*e*f) : s = -t := by
  have hf : f ≠ 0 := by
    intro h
    rw [h,mul_zero] at x
    exact mul_ne_zero ha hv x
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd he) hf)
  linear_combination v * cross - e * x - d * y

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

def signFor (v f : Bi K) (i : ι) (s : K) : Prop :=
  P.T i * v.eval (P.L.line i) = C s * P.D i * f.eval (P.L.line i)

theorem signs {f v : Bi K} (hf : P.data.fit univ (f^2) (v^2)) (i : ι) :
    ∃ s : K,s ≠ 0 ∧ P.signFor v f i s := by
  have h := hf i (mem_univ i)
  simp only [Data.err,data,eval_pow,sub_eq_zero,← mul_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨1,one_ne_zero,by simpa [signFor] using e⟩
  exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by simpa [signFor] using e⟩

theorem flip {v f : Bi K} (h : P.LinearZeros v) {z w : K × K}
    (hz : z ∈ P.rich) (hw : w ∈ P.rich) (ne : z ≠ w)
    {i j : ι} (hi : i ∈ P.through z) (hj : j ∈ P.through w)
    {s t : K} (hs : P.signFor v f i s) (ht : P.signFor v f j t) : s = -t := by
  have ij : i ≠ j := by rintro rfl; exact ne (P.one_place h hz hw hi hj)
  obtain ⟨a,ha,e⟩ := P.meet ij
  change P.val i a = P.val j a at e
  have notRich : P.mark i a ∉ P.rich := by
    intro bad
    have zi := P.one_place h hz bad hi (P.through_iff.mpr rfl)
    have wj := P.one_place h hw bad hj (P.through_iff.mpr e.symm)
    exact ne (zi.trans wj.symm)
  have h2 : (P.linesAt a (P.val i a)).card = 2 := by
    have hu : ¬ 3 ≤ (P.linesAt a (P.val i a)).card :=
      fun hc => notRich (P.mem_rich.mpr ⟨ha,hc⟩)
    have := P.two ij e
    omega
  have hn : (v.eval (P.L.line i)).eval a ≠ 0 := by
    intro hv
    have he := P.linear_root h hz hi hv
    have eq : P.mark i a = z := Prod.ext he
      ((congrArg (P.val i) he).trans (P.through_iff.mp hi))
    exact notRich (eq.symm ▸ hz)
  have x := congrArg (eval a) hs
  have y := congrArg (eval a) ht
  simp only [eval_mul,eval_C] at x y
  have ee : (P.L.line i).eval a = (P.L.line j).eval a := e
  rw [← eval_same ee v,← eval_same ee f] at y
  exact opposite (P.T_good ha h2.ge) (P.ordinary_D ij ha e h2)
    (P.ordinary_D ij.symm ha e.symm (by rw [← e];exact h2)) hn (P.sign ij e h2) x y

theorem contradiction (ht : (2:K) ≠ 0) {g u : Bi K} (h : P.Small g u) : False := by
  obtain ⟨p,v,hp,hv,fit⟩ := P.make_linear ht h
  obtain ⟨z,hz,w,hw,r,hr,nzw,nzr,nwr⟩ := two_lt_card.mp h.many
  have occ {y} (hy : y ∈ P.rich) : (P.through y).Nonempty :=
    (P.mem_sites.mp (mem_filter.mp hy).1).2
  obtain ⟨i,hi⟩ := occ hz
  obtain ⟨j,hj⟩ := occ hw
  obtain ⟨k,hk⟩ := occ hr
  obtain ⟨f,_,e⟩ := P.triple_square ht hp (P.mem_rich.mp hz).2 (P.root_on_line hp hv fit hz)
  rw [e] at fit
  obtain ⟨x,xn,hx⟩ := P.signs fit i
  obtain ⟨y,_,hy⟩ := P.signs fit j
  obtain ⟨t,_,ht'⟩ := P.signs fit k
  exact triangle ht xn (P.flip hv hz hw nzw hi hj hx hy) (P.flip hv hz hr nzr hi hk hx ht')
    (P.flip hv hw hr nwr hj hk hy ht')

/-- Any q+2 graphs in odd characteristic with distinct slopes, meeting only
over q+1 specified abscissas, have at least 2q-2 sites of odd multiplicity. -/
theorem lower_bound (ht : (2:K) ≠ 0) {q : ℕ} (hq : 3 ≤ q) (odd : Odd q)
    (hm : Fintype.card ι = q+2) : 2*q-2 ≤ P.odds.card := by
  by_contra! h
  obtain ⟨_,_,hs⟩ := P.reduce ht hq odd hm h
  exact P.contradiction ht hs

end Pencil
end OddSecants
