import LargeSingular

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

variable {h r v d : Bi K}

theorem square_res (gh : Q.g = h^2) (uv : Q.u = r*v^2) (hi : i ∈ Q.good) :
    ∃ f, r.eval (P.L.line i) = f^2 := by
  let b := P.L.line i
  let t := sepPoly (P.single i \ B)
  have nv : v.eval b ≠ 0 := by
    intro e
    apply (Q.both hi).2
    rw [uv,eval_mul,eval_pow,show v.eval (P.L.line i) = 0 from e,zero_pow (by decide : 2 ≠ 0),mul_zero]
  have eq := Q.trim hi
  rw [uv,gh,eval_pow,eval_mul,eval_pow] at eq
  have e : (P.D i * h.eval b)^2 = (t * v.eval b)^2 * r.eval b := by
    unfold t b
    rw [mul_pow,mul_pow,← eq]
    ring
  obtain ⟨f,_,ef⟩ := cancel_square (mul_ne_zero (sep_ne _) nv) e
  exact ⟨f,ef⟩

theorem den_singular (gh : Q.g = h^2) (uv : Q.u = r*v^2) (sr : Squarefree r)
    (hd : RadicalOf (Q.z*Q.u) d) (hr : value w r = 0) (hw : 2 ≤ P.wt w) :
    Thick w 2 d := by
  have dr : r ∣ d := hd.cover r sr (dvd_mul_of_dvd_right ⟨_,uv⟩ _)
  apply thick_pair P hw
  intro j hj
  by_cases hj' : j ∈ Q.good
  · obtain ⟨f,hf⟩ := Q.square_res gh uv hj'
    have e : (r.eval (P.L.line j)).eval w.1 = 0 :=
      (on_path (z:=w) (b:=P.L.line j) (P.through_iff.mp hj) r).trans hr
    obtain ⟨k,hk⟩ := dr
    rw [hk,eval_mul,hf]
    rw [hf,eval_pow,sq,mul_self_eq_zero] at e
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr e) _) _
  rw [Q.inactive_line hd hj']
  exact dvd_zero _

theorem vertex (hi : i ∈ Q.good) (hw : i ∈ P.through w)
    (hu : value w Q.u = 0) (hg : value w Q.g ≠ 0) : 3 ≤ P.wt w := by
  have e := congrArg (eval w.1) (Q.trim hi)
  simp only [eval_mul,eval_pow,on_path (z:=w) (b:=P.L.line i) (P.through_iff.mp hw),
    hu,mul_zero] at e
  have j := (mul_eq_zero.mp e.symm).resolve_right hg
  rw [sq,mul_self_eq_zero] at j
  have d := D_root P j
  rw [P.through_iff.mp hw] at d
  exact d

end Pair

end Larger

end OddSecants
