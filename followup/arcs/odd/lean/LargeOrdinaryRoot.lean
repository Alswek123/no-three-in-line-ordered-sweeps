import LargeFlips

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {x : K} {t : Finset K} {r d u : K[X]}

theorem exact_product (nt : u.eval x ≠ 0)
    (hr : r.eval x = 0) (eq : r*d^2 = sepPoly t ^ 2 * u) :
    x ∈ t ∧ (X-C x)^2 ∣ r ∧ ¬(X-C x)^3 ∣ r := by
  have ev := congrArg (eval x) eq
  rw [eval_mul,eval_mul,hr,zero_mul,eval_pow,sq] at ev
  have z := (mul_eq_zero.mp ev.symm).resolve_right nt
  rw [mul_self_eq_zero] at z
  have hx : x ∈ t := by_contra fun h => ((sep_eval _ _).mpr h) z
  rw [sep_pop hx,mul_pow,mul_assoc] at eq
  have ne : ¬(X-C x)^3 ∣ r*d^2 := by
    rw [eq,show (3:ℕ)=2+1 from rfl,pow_succ,mul_dvd_mul_iff_left
      (pow_ne_zero _ (X_sub_C_ne_zero _)),dvd_iff_isRoot,IsRoot.def,eval_mul,eval_pow]
    exact mul_ne_zero (pow_ne_zero _ ((sep_eval _ _).mpr (by simp))) nt
  have nd : d.eval x ≠ 0 := by
    intro e
    apply ne
    rw [show (3:ℕ)=1+2 from rfl,pow_add,pow_one]
    exact mul_dvd_mul (dvd_iff_isRoot.mpr hr) (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr e) _)
  exact ⟨hx,(root_coprime nd).pow.dvd_of_dvd_mul_right ⟨_,eq⟩,
    fun h => ne (dvd_mul_of_dvd_left h _)⟩

theorem transverse {p : Bi K} {b : K[X]} {w : K × K} (hb : b.eval w.1 = w.2)
    (hd : (X-C w.1)^2 ∣ p.eval b) (hs : ¬Thick w 2 p) :
    ((partY p).eval b).eval w.1 ≠ 0 := by
  intro h
  apply hs
  intro c hc
  obtain ⟨v,e,hv⟩ := diff_path p b
  have t : X-C w.1 ∣ c-b := by rw [dvd_iff_isRoot,IsRoot.def,eval_sub,hc,hb,sub_self]
  have u : X-C w.1 ∣ v.eval c := by
    rw [dvd_iff_isRoot,IsRoot.def,Pencil.eval_same (hc.trans hb.symm),e]
    exact h
  have f := mul_dvd_mul t u
  rw [← sq,← hv] at f
  simpa only [sub_add_cancel] using dvd_add f hd

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}

namespace Pair
variable {a : ℕ} (Q : Pair P B a) {g v : Bi K} {w : K × K} {i : ι}

theorem regular_root (e : Q.g = g*v^2)
    (hi : i ∈ Q.good) (hw : i ∈ P.through w) (hg : value w g = 0) (hu : value w Q.u ≠ 0) :
    P.wt w = 1 ∧ (X-C w.1)^2 ∣ g.eval (P.L.line i) ∧
    ¬(X-C w.1)^3 ∣ g.eval (P.L.line i) := by
  have hv := P.through_iff.mp hw
  have hg' : (g.eval (P.L.line i)).eval w.1 = 0 := (on_path hv _).trans hg
  have hu' : (Q.u.eval (P.L.line i)).eval w.1 ≠ 0 := (on_path hv _).trans_ne hu
  have h := Q.trim hi
  rw [e,eval_mul,eval_pow] at h
  have he : g.eval (P.L.line i) * (v.eval (P.L.line i) * P.D i)^2 =
      sepPoly (P.single i \ B)^2 * Q.u.eval (P.L.line i) := by rw [h];ring
  obtain ⟨hx,hx'⟩ := exact_product hu' hg' he
  have f := (mem_filter.mp (mem_sdiff.mp hx).1).2
  rw [hv] at f
  exact ⟨f,hx'⟩

end Pair

end Larger

end OddSecants
