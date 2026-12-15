import LargeOrdinary

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}
variable {a : ℕ} {i j : ι} {w : K × K} {x : K}

namespace Pair
variable (Q : Pair P B a)

variable {h v : Bi K} {s t : K}

def common (r : Bi K) := Q.hits (fun w => value w r = 0 ∧ value w Q.u = 0)

theorem sign_choice (gh : Q.g = h^2) (uv : Q.u = v^2) (hi : i ∈ Q.good) :
    ∃ s : K, s ≠ 0 ∧ P.signFor v (C (sepPoly B)*h) i s := by
  have e := Q.fits i hi
  rw [gh,uv,← mul_pow] at e
  simp only [Data.err,Pencil.data,eval_pow,sub_eq_zero,← mul_pow] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with f|f
  · exact ⟨1,one_ne_zero,by simpa [Pencil.signFor] using f⟩
  exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by simpa [Pencil.signFor] using f⟩

theorem flip_sign (uv : Q.u = v^2)
    (hi : i ∈ Q.good \ Q.common Q.g) (hij : j ∉ avoid P i)
    {f : Bi K} (hs : P.signFor v f i s) (ht : P.signFor v f j t) : s = -t := by
  obtain ⟨gi,ni⟩ := mem_sdiff.mp hi
  obtain ⟨ne,x,hx,e,h2⟩ := unblocked hij
  let w := P.mark i x
  have hwi : i ∈ P.through w := P.through_iff.mpr rfl
  have hn : (v.eval (P.L.line i)).eval x ≠ 0 := by
    intro nv
    have zu : value w Q.u = 0 := by
      rw [uv,map_pow,← on_path (z:=w) (b:=P.L.line i) rfl]
      exact pow_eq_zero_of_le (by decide : 1 ≤ 2) (by rw [pow_one];exact nv)
    have ng : value w Q.g ≠ 0 := fun h => ni (mem_filter.mpr ⟨gi,w,hwi,h,zu⟩)
    have t : 3 ≤ (P.linesAt x (P.val i x)).card := Q.vertex gi hwi zu ng
    omega
  have a := congrArg (eval x) hs
  have b := congrArg (eval x) ht
  simp only [eval_mul,eval_C] at a b
  have ee : (P.L.line i).eval x = (P.L.line j).eval x := e
  rw [← Pencil.eval_same ee v,← Pencil.eval_same ee f] at b
  exact opposite (P.T_good hx h2.ge) (P.ordinary_D ne hx e h2)
    (P.ordinary_D ne.symm hx e.symm (by rw [← e];exact h2)) hn (P.sign ne e h2) a b

theorem g_odd [IsAlgClosed K] (h2 : (2:K) ≠ 0) {q : ℕ}
    (hq : RangeQ a q) (hm : Fintype.card ι = q+1+a) :
    ∃ r v, Squarefree r ∧ 0 < td r ∧ Q.g = r*v^2 := by
  rcases square_or_odd Q.gn with ⟨h,gh⟩|hr
  · obtain ⟨v,uv⟩ := Q.u_square hq hm gh
    let S := Q.good \ Q.common Q.g
    have hn : 2*(4*a+1) < S.card := by
      have hu := Q.ud
      have hg := Q.gd
      have h1 : (Q.common Q.g).card ≤ 2*(2*a+2)*(4*a) :=
        (Q.hit_common Q.gn Q.cop).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega))
      have h3 : Q.good.card ≤ S.card + (Q.common Q.g).card := card_le_card_sdiff_add_card
      have := Q.count
      unfold RangeQ at hq
      nlinarith
    have hS : ∀ i ∈ S, (avoid P i).card ≤ 4*a+1 := by
      intro i hi
      have := Q.budget_line (mem_sdiff.mp hi).1
      have := Q.ud
      exact (avoid_bound P i).trans (by omega)
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := pick_three hn hS
    obtain ⟨x,hx,ex⟩ := Q.sign_choice gh uv (mem_sdiff.mp hi).1
    obtain ⟨y,_,ey⟩ := Q.sign_choice gh uv (mem_sdiff.mp hj).1
    obtain ⟨z,_,ez⟩ := Q.sign_choice gh uv (mem_sdiff.mp hk).1
    exact (triangle h2 hx (Q.flip_sign uv hi ij ex ey)
      (Q.flip_sign uv hi ik ex ez) (Q.flip_sign uv hj jk ey ez)).elim
  exact hr

end Pair

end Larger

end OddSecants
