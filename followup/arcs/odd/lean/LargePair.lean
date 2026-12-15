import LargePoles

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}

def active (P : Pencil ι K) (z : Bi K) : Finset ι :=
  univ.filter (fun i => z.eval (P.L.line i) ≠ 0)

theorem active_card (P : Pencil ι K) {z : Bi K} (nz : z ≠ 0) :
    Fintype.card ι ≤ (active P z).card + td z := by
  have he : (univ \ active P z).card ≤ td z := by
    by_contra! h
    apply nz
    apply P.L.small_zero _ _ h
    intro i hi
    by_contra e
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [card_sdiff (subset_univ _),card_univ] at he
  omega

structure Pair (P : Pencil ι K) (B : Finset K) (a : ℕ) where
  g : Bi K
  u : Bi K
  z : Bi K
  gn : g ≠ 0
  un : u ≠ 0
  zn : z ≠ 0
  gd : td g + td z ≤ 2*a+2
  ud : td u + td z ≤ 4*a
  cop : IsRelPrime g u
  free : Free P B
  fits : P.data.fit (active P z) (C (sepPoly B)^2*g) u

def RangeQ (a q : ℕ) : Prop := 34*a^2+52*a+21 ≤ q

theorem pair_exists {a q : ℕ} (ha : 1 ≤ a) (hq : RangeQ a q)
    (hm : Fintype.card ι = q+1+a) (free : Free P B) (hb : B.card+1 = a)
    (hj : P.cost ≤ 2*a*(q-1)) : Nonempty (Pair P B a) := by
  unfold RangeQ at hq
  have d : 2*P.cost < tri (q-3*a+1) := by
    have hc := tri_twice (q-3*a+1)
    have he : q-3*a+3*a=q := by omega
    have hf := Nat.mul_le_mul_left (2*a) (show q-1 ≤ q by omega)
    have hh : 10*a ≤ q-3*a := by omega
    nlinarith [Nat.mul_le_mul_right (q-3*a) hh]
  have ex := P.data.has_pair P.compatible univ (q-3*a) d
  obtain ⟨e,he,p,v,h⟩ := P.data.choose_least (s:=univ) (d:=q-3*a)
    (by rw [card_univ,hm];omega) ex
  have d' : e*(q+1+a-e) ≤ 2*P.cost := by rw [← hm];exact P.bound h
  have bound : e ≤ 4*a := by
    by_contra! lt
    have hc : 0 ≤ (e-(4*a+1))*(q-3*a-e) := Nat.zero_le _
    have h1 : (e-(4*a+1))+(4*a+1)=e := by omega
    have h2 : (q-3*a-e)+3*a+e=q := by omega
    have h3 : q+1+a-e+e=q+1+a := by omega
    have hc' := Nat.mul_le_mul_left (2*a) (show q-1 ≤ q by omega)
    zify [show 4*a+1 ≤ e by omega,show 3*a ≤ q by omega,he,show e ≤ q+1+a by omega] at hc d'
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

end Larger

end OddSecants
