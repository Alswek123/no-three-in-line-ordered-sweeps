import StepBounds

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}

theorem broad_pair {a d q : ℕ} (hd : 2 ≤ d) (hq : Wide d q) (ha : 1 ≤ a)
    (hm : Fintype.card ι = q+1+a) (free : Free P B)
    (hj : P.cost ≤ 2*d*(q+1) + d*d) : Nonempty (Pair P B (width d)) := by
  have l := wide_le hd hq
  have w : width d+1=2*d := by unfold width;omega
  have j : 2*P.cost ≤ 4*d*(q+1)+2*d*d := by nlinarith
  have f : q-4*d+4*d=q := by omega
  have e1 : 2*P.cost < tri (q-4*d+1) := by
    have e := tri_twice (q-4*d+1)
    have t : (q-4*d+1)*(q-4*d+2) ≥ 16*d*(q-4*d+2) :=
      Nat.mul_le_mul_right _ (by omega)
    have eq : d*(q-4*d+2)+4*d*d = d*q+2*d := by
      nlinarith only [congrArg (fun a : ℕ => d*a) f]
    have u := Nat.mul_le_mul_left d l
    nlinarith only [e,t,eq,j,u,hd]
  have ex := P.data.has_pair P.compatible univ (q-4*d) e1
  obtain ⟨e,he,p,v,h⟩ := P.data.choose_least (s:=univ) (d:=q-4*d)
    (by rw [card_univ,hm];omega) ex
  have lim : e*(q+1+a-e) ≤ 4*d*(q+1)+2*d*d := by
    rw [← hm];exact (P.bound h).trans j
  have bound : e ≤ 4*d := by
    by_contra! lt
    have hc : 0 ≤ (e-(4*d+1))*(q-4*d-e) := Nat.zero_le _
    have h1 : e-(4*d+1)+(4*d+1)=e := by omega
    have h2 : q-4*d-e+4*d+e=q := by omega
    have h3 : q+1+a-e+e=q+1+a := by omega
    have he' : e*(q+1-e) ≤ 4*d*(q+1)+2*d*d :=
      (Nat.mul_le_mul_left e (show q+1-e ≤ q+1+a-e by omega)).trans lim
    unfold Wide at hq
    zify [show 4*d+1 ≤ e by omega,show 4*d ≤ q by omega,f,show e ≤ q+1 by omega] at hc he'
    nlinarith
  obtain ⟨g,u,z,cop,fg,fu⟩ := UniqueFactorizationMonoid.exists_reduced_factors p h.gn v
  have nz := left_ne_zero_of_mul (fg.symm ▸ h.gn : z*g≠0)
  have ng := right_ne_zero_of_mul (fg.symm ▸ h.gn : z*g≠0)
  have nu := right_ne_zero_of_mul (fu.symm ▸ h.un : z*u≠0)
  have gd := h.left
  have ud := h.right
  rw [← fg,td_mul nz ng] at gd
  rw [← fu,td_mul nz nu] at ud
  have fit : P.data.fit (active P z) g u := by
    intro i hi
    have t := h.ok i (mem_univ _)
    rw [← fg,← fu,P.data.err_mul] at t
    exact (mul_eq_zero.mp t).resolve_left (mem_filter.mp hi).2
  have n := active_card P nz
  obtain ⟨G,eG⟩ := strip free (show td g < (active P z).card by omega) fit
  have nE : C (sepPoly B) ≠ 0 := C_ne_zero.mpr (sep_ne _)
  rw [eG] at ng fit gd
  have nG := right_ne_zero_of_mul ng
  rw [td_mul (pow_ne_zero _ nE) nG,sq,td_mul nE nE,td_C,sep_deg] at gd
  refine ⟨G,u,z,nG,nu,nz,by omega,by omega,?_,free,fit⟩
  exact fun _ hd hv => cop (by rw [eG];exact dvd_mul_of_dvd_right hd _) hv
end Larger.Inverse

end OddSecants
