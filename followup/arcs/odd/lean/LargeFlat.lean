import LargeSimple

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {x m : K} {a b c f : K[X]} {w : K × K} {p : Bi K} {n : ℕ}

theorem Simple.comp (h : Simple x (a-C m)) (d : (X-C x)^n ∣ f.comp a) :
    (X-C m)^n ∣ f := by
  have e : a.eval x = m := by
    have := h.eval
    rwa [eval_sub,eval_C,sub_eq_zero] at this
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have r : X-C m ∣ f := by
      have d' := (dvd_pow_self (X-C x) (Nat.succ_ne_zero n)).trans d
      rwa [dvd_iff_isRoot,IsRoot.def,eval_comp,e,← IsRoot.def,← dvd_iff_isRoot] at d'
    obtain ⟨v,hv,hvx⟩ := h
    obtain ⟨g,rfl⟩ := r
    rw [pow_succ',mul_comp,sub_comp,X_comp,C_comp,hv,mul_assoc,
      mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at d
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) (ih ((root_coprime hvx).pow_left.dvd_of_dvd_mul_left d))

theorem param_eval (a b : K[X]) (x : K) (p : Bi K) :
    (param a b p).eval x = value (a.eval x,b.eval x) p := by
  have h : (evalRingHom x).comp (param a b) = value (a.eval x,b.eval x) := by
    refine hom_ext (fun d => ?_) ?_ ?_ <;> simp
  exact DFunLike.congr_fun h p

@[simp] theorem pdx (a b : K[X]) (z : K × K) : param a b (DX z) = a-C z.1 := by
  rw [show DX z = xx K - cc z.1 from map_sub C _ _,map_sub,paramx,paramc]

@[simp] theorem pdy (a b : K[X]) (z : K × K) : param a b (DY z) = b-C z.2 := by
  rw [show DY z = yy K - cc z.2 from rfl,map_sub,paramy,paramc]

theorem root_of_val (h : a.eval x = m) : X-C x ∣ a-C m := by
  rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,h,sub_self]

theorem Thick.param_order [Infinite K] (hp : Thick w n p)
    (ha : a.eval x = w.1) (hb : b.eval x = w.2) :
    (X-C x)^n ∣ param a b p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hp.pieces
    rw [map_add,map_mul,map_mul,pdx,pdy,pow_succ']
    exact dvd_add (mul_dvd_mul (root_of_val ha) (ih hu)) (mul_dvd_mul (root_of_val hb) (ih hv))

theorem Thick.param_diff [Infinite K] (hp : Thick w n p)
    (ha : a.eval x = w.1) (hb : b.eval x = w.2) (hc : c.eval x = w.2)
    (hd : (X-C x)^2 ∣ b-c) :
    (X-C x)^(n+1) ∣ param a b p-param a c p := by
  induction n generalizing p with
  | zero =>
    rw [pow_one,dvd_iff_isRoot,IsRoot.def,eval_sub,param_eval,param_eval,hb,hc,sub_self]
  | succ n ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hp.pieces
    have h1 := dvd_add (mul_dvd_mul (root_of_val ha) (ih hu)) (mul_dvd_mul (root_of_val hb) (ih hv))
    rw [← pow_succ'] at h1
    have h2 := mul_dvd_mul hd (hv.param_order ha hc)
    rw [← pow_add,show 2+n=n+1+1 by omega] at h2
    convert dvd_add h1 h2 using 1
    simp only [map_add,map_mul,pdx,pdy]
    ring

end Larger

end OddSecants
