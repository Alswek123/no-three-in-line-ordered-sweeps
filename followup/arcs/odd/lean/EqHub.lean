import EqCubic
noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

theorem residual_on {i : ι} {v : Bi K} (h : ∀ z ∈ P.rich, Twice (P.L.eqn i * v) z)
    {z : K × K} (hz : z ∈ P.richOn i) : (v.eval (P.L.line i)).eval z.1 = 0 := by
  let b := P.L.line i + (X-C z.1)
  have hi : (P.L.line i).eval z.1 = z.2 := P.through_iff.mp (mem_filter.mp hz).2
  have he : b.eval z.1 = z.2 := by simp [b,hi]
  have dv := h z (mem_filter.mp hz).1 b he
  have e : (P.L.eqn i).eval b = X-C z.1 := by simp [Graphs.eqn,b]
  rw [eval_mul,e,pow_two,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at dv
  rw [eval_same (hi.trans he.symm) v]
  exact dvd_iff_isRoot.mp dv

theorem residual_off {i : ι} {v : Bi K} {z : K × K}
    (h : Twice (P.L.eqn i * v) z) (off : i ∉ P.through z) : Twice v z := by
  intro b hb
  have n : ((P.L.eqn i).eval b).eval z.1 ≠ 0 := by
    rw [Graphs.eqn,eval_sub,eval_X,eval_C,eval_sub,hb]
    exact sub_ne_zero.mpr (Ne.symm (mt P.through_iff.mpr off))
  have dv := h b hb
  rw [eval_mul] at dv
  exact (root_coprime n).pow_left.dvd_of_dvd_mul_left dv

theorem residual_vanish (ht : (2:K) ≠ 0) {i : ι} {v : Bi K} (vn : v ≠ 0) (d : td v ≤ 2)
    (h : ∀ z ∈ P.rich, Twice (P.L.eqn i * v) z)
    (hi : 1 < (P.richOn i).card) (many : 4 ≤ P.rich.card) :
    v.eval (P.L.line i) = 0 := by
  have b := (td_eval (P.L.small i)).trans d
  by_cases hc : 2 < (P.richOn i).card
  · let B := (P.richOn i).image Prod.fst
    have eq : B.card = (P.richOn i).card :=
      card_image_of_injOn (fun _ hz _ hw e => Classical.byContradiction fun ne => P.on_inj hz hw ne e)
    have dv : sepPoly B ∣ v.eval (P.L.line i) := by
      apply sep_dvd
      intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      exact P.residual_on h hz
    by_contra n
    have := (natDegree_le_of_dvd dv n).trans b
    rw [sep_deg,eq] at this
    omega
  have off : 1 < (P.rich \ P.richOn i).card := by
    rw [card_sdiff (show P.richOn i ⊆ P.rich from filter_subset _ _)]
    omega
  have aux {z : K × K} (hz : z ∈ P.rich \ P.richOn i) : Twice v z := by
    obtain ⟨a,b'⟩ := mem_sdiff.mp hz
    exact P.residual_off (h z a) (fun e => b' (mem_filter.mpr ⟨a,e⟩))
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp off
  obtain ⟨l,n,f,df,e⟩ := scaled_square ht d vn (aux hz) (aux hw) ne.symm
  have root {a : K × K} (ha : a ∈ P.richOn i) : (f.eval (P.L.line i)).eval a.1 = 0 := by
    have s := congrArg (fun p : Bi K => (p.eval (P.L.line i)).eval a.1) e
    apply sq_eq_zero_iff.mp
    simpa [P.residual_on h ha] using s.symm
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp hi
  have f0 : f.eval (P.L.line i) = 0 := by
    apply Classical.byContradiction
    intro n'
    exact P.on_inj hx hy xy (unique_linear_root ((td_eval (P.L.small i)).trans df) n'
      (root hx) (root hy))
  have s := congrArg (eval (P.L.line i)) e
  simpa [cc,f0,n] using s

/-- In equality, for q at least 9 and no fourfold point, deletion of one
index eliminates every triple. -/
theorem triple_hub (ht : (2:K) ≠ 0) {q : ℕ} (hq : 9 ≤ q) (hm : Fintype.card ι = q+2)
    (eq : P.odds.card = 2*q-2) (tr : P.Triples) :
    ∃ i, ∀ z ∈ P.rich, i ∈ P.through z := by
  obtain ⟨u,n,d,h⟩ := P.cubic_pair hq hm eq tr
  obtain ⟨i,hi⟩ := P.overlap hq hm eq tr
  have dv : P.L.eqn i ∣ u := dvd_iff_isRoot.mpr (P.on_zero d h hi)
  obtain ⟨v,rfl⟩ := dv
  have nv := right_ne_zero_of_mul n
  rw [td_mul (P.L.eqn_ne i) nv,P.L.eqn_deg] at d
  have h4 : 4 ≤ P.rich.card := by have := (P.count3 tr).2;omega
  have dv' : P.L.eqn i ∣ v := dvd_iff_isRoot.mpr (P.residual_vanish ht nv (by omega) h hi h4)
  obtain ⟨w,rfl⟩ := dv'
  have nw := right_ne_zero_of_mul nv
  rw [td_mul (P.L.eqn_ne i) nw,P.L.eqn_deg] at d
  refine ⟨i,?_⟩
  intro z hz
  by_contra off
  have dw := P.residual_off (P.residual_off (h z hz) off) off
  apply nw
  apply P.L.small_zero (P.through z)
  · intro j hj
    exact deg_one_vanish ((td_eval (P.L.small j)).trans (by omega))
      (dw _ (P.through_iff.mp hj))
  change td w < P.wt z
  rw [tr z hz]
  omega
end Pencil
end OddSecants
