import EqLocal
noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

theorem mark_val (i : ι) (x y : K) :
    P.val i x = P.val i y + P.mSlope i * (x-y) := by
  have h := P.L.small i
  unfold val mSlope
  by_cases z : (P.L.line i).natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero z]
    simp
  obtain ⟨a,_,b,e⟩ := natDegree_eq_one.mp (show (P.L.line i).natDegree = 1 by omega)
  rw [← e]
  simp
  ring

theorem choose_other {z w : K × K} (ne : z ≠ w) (h4 : P.wt w = 4) :
    ∃ j ∈ P.through w, j ∉ P.through z := by
  by_contra! h
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < P.wt w by omega)
  have e := P.L.root_unique ij (a:=z.1) (b:=w.1)
    ((P.through_iff.mp (h i hi)).trans (P.through_iff.mp (h j hj)).symm)
    ((P.through_iff.mp hi).trans (P.through_iff.mp hj).symm)
  exact ne (Prod.ext e (((P.through_iff.mp (h i hi)).symm.trans
    (congrArg (P.val i) e)).trans (P.through_iff.mp hi)))

theorem quartet {g u : Bi K} (fit : P.data.fit univ g u) (deg : td u ≤ 4)
    {z : K × K} (hz : z ∈ P.rich) (h4 : P.wt z = 4) {i : ι} (hi : i ∈ P.through z) :
    ∃ a : K, u.eval (P.L.line i) = C a * (X-C z.1)^4 := by
  apply line_power ((td_eval (P.L.small i)).trans deg)
  simpa only [h4] using P.through_pole fit hz hi

/-- Restrict to a line through a second quadruple point w. The scaling
of the leading coefficients at z is the fourth power of a linear
function of the slope. This also handles equal first coordinates. -/
theorem scale_at {g u : Bi K} (fit : P.data.fit univ g u) (deg : td u ≤ 4)
    {z w : K × K} (hz : z ∈ P.rich) (h4 : P.wt z = 4)
    {j : ι} (off : j ∉ P.through z) {b : K}
    (ej : u.eval (P.L.line j) = C b * (X-C w.1)^4)
    {i : ι} (hi : i ∈ P.through z) :
    u.eval (P.L.line i) =
      C ((b / (z.2 - P.val j z.1)^4) * (P.val i w.1 - P.val j w.1)^4) * (X-C z.1)^4 := by
  have ij : i ≠ j := by rintro rfl;exact off hi
  obtain ⟨x,_,e⟩ := P.meet ij
  obtain ⟨a,ea⟩ := P.quartet fit deg hz h4 hi
  have ev := eval_same e u
  rw [ea,ej] at ev
  simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X] at ev
  change P.val i x = P.val j x at e
  have n : z.2 - P.val j z.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt P.through_iff.mpr off))
  have nx : x-z.1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,P.through_iff.mp hi] at e
    exact n (sub_eq_zero.mpr e)
  have p : z.2 - P.val j z.1 = (P.mSlope j - P.mSlope i)*(x-z.1) := by
    rw [P.mark_val i x z.1,P.mark_val j x z.1,P.through_iff.mp hi] at e
    linear_combination e
  have d : P.val i w.1 - P.val j w.1 = (P.mSlope j-P.mSlope i)*(x-w.1) := by
    rw [P.mark_val i x w.1,P.mark_val j x w.1] at e
    linear_combination e
  have f : a = b / (z.2 - P.val j z.1)^4 * (P.val i w.1-P.val j w.1)^4 := by
    rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 4 n),p,d]
    linear_combination (P.mSlope j-P.mSlope i)^4 * ev
  rw [ea,f]

theorem two_quartets (ht : (2:K) ≠ 0) {g u : Bi K} (fit : P.data.fit univ g u)
    (deg : td u ≤ 4) (un : u ≠ 0) {z w : K × K} (hz : z ∈ P.rich) (hw : w ∈ P.rich)
    (h4 : P.wt z = 4) (k4 : P.wt w = 4) (ne : z ≠ w) : False := by
  obtain ⟨j,hj,off⟩ := P.choose_other ne k4
  obtain ⟨b,ej⟩ := P.quartet fit deg hw k4 hj
  let p := z.2 - P.val j z.1
  let d := fun i => P.val i w.1 - P.val j w.1
  let A := (b / p^4) * ((sepPoly (P.A.erase z.1)).eval z.1)^2
  let B := (P.outside z)^2 * (g.eval (C z.2)).eval z.1
  have e (i) (hi : i ∈ P.through z) :
      A * d i ^ 4 = nodeProd (P.through z) P.mSlope i ^ 2 * B := by
    unfold A d p B
    linear_combination P.local_ratio fit hz h4 hi (P.scale_at fit deg hz h4 off ej hi)
  have bn : B ≠ 0 := by
    intro zero
    have vanish {i} (hi : i ∈ P.through z) : u.eval (P.L.line i) = 0 := by
      have t := e i hi
      rw [zero,mul_zero] at t
      have r : (sepPoly (P.A.erase z.1)).eval z.1 ≠ 0 := (sep_eval _ _).mpr (by simp)
      have c : b/p^4 * d i^4 = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 r)
        unfold A at t
        linear_combination t
      rw [P.scale_at fit deg hz h4 off ej hi]
      change C (b/p^4 * d i^4) * _ = _
      rw [c,map_zero,zero_mul]
    obtain ⟨k,hk,off'⟩ := P.choose_other ne.symm h4
    have zeroj := P.scale_at fit deg hw k4 off' (w:=z) (b:=0)
      (by rw [vanish hk,map_zero,zero_mul]) hj
    apply un
    apply P.L.small_zero (insert j (P.through z))
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · simpa using zeroj
      exact vanish h
    rw [card_insert_of_not_mem off,show (P.through z).card = 4 from h4]
    omega
  have pn : p ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt P.through_iff.mpr off))
  apply scaled_nodes ht (P.through z) P.mSlope d h4 P.mSlope_inj.injOn
    (t:=w.1-z.1) (v:=P.mSlope j) (r:=A/B) _ pn
  · intro i hi h
    have t := e i hi
    rw [h,zero_pow (by decide : 4 ≠ 0),mul_zero] at t
    have c : nodeProd (P.through z) P.mSlope i ≠ 0 := prod_ne_zero_iff.mpr
      (fun k hk => sub_ne_zero.mpr (P.mSlope_inj.ne (mem_erase.mp hk).1.symm))
    exact mul_ne_zero (pow_ne_zero _ c) bn t.symm
  · intro i hi
    rw [div_mul_eq_mul_div,eq_div_iff bn]
    exact (e i hi).symm
  intro i hi
  unfold d p
  rw [P.mark_val i w.1 z.1,P.mark_val j w.1 z.1,P.through_iff.mp hi]
  ring
end Pencil
end OddSecants
