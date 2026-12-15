import TinyChart

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}

theorem cast_zero (F : Type*) [Field F] [Fintype F] : (Fintype.card F : F) = 0 := by
  have s : ∑ i : F, (i+(1:F)) = ∑ i : F, i :=
    Fintype.sum_equiv (Equiv.addRight (1:F)) _ _ (fun _ => rfl)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at s
  exact add_left_cancel (s.trans (add_zero _).symm)

theorem seven_not_three (hq : Fintype.card F = 7) : (3:F) ≠ 0 := by
  have e := cast_zero F
  rw [hq] at e
  norm_num at e
  intro h
  exact (one_ne_zero : (1:F) ≠ 0) (by linear_combination e - 2*h)

theorem no_three_solo (h : PairClean S) (hq : Fintype.card F = 7)
    (hp : Solo S l p) (hx : Solo S l x) (hy : Solo S l y)
    (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y) : False := by
  obtain ⟨N⟩ := h.normal
  obtain ⟨m,b,a⟩ := N.placed hp.2.1.ge
  obtain ⟨i,pi,_⟩ := N.coords a hp.1
  obtain ⟨j,xj,_⟩ := N.coords a hx.1
  obtain ⟨k,yk,_⟩ := N.coords a hy.1
  have u := N.mid a hp hx hy.1 pi xj yk px py xy
  have v := N.mid a hp hy hx.1 pi yk xj py px xy.symm
  exact mul_ne_zero (seven_not_three hq) (sub_ne_zero.mpr (N.diff xj yk xy))
    (by linear_combination u-v)

theorem ends_meet (ht : (2:F) ≠ 0) (h : PairClean S) {r z : PG F} (lr : l ≠ r)
    (hp : Solo S l p) (hx : Solo S l x) (hy : y ∈ pts S l)
    (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y) (hz : Solo S r z) :
    Inc r y := by
  obtain ⟨N⟩ := h.normal
  obtain ⟨m,b,a⟩ := N.placed hp.2.1.ge
  obtain ⟨n,c,u⟩ := N.placed hz.2.1.ge
  obtain ⟨i,pi,ei⟩ := N.coords a hp.1
  obtain ⟨j,xj,ej⟩ := N.coords a hx.1
  obtain ⟨k,yk,ek⟩ := N.coords a hy
  obtain ⟨w,zw,ew⟩ := N.coords u hz.1
  rw [N.incidence u yk,← ew]
  refine close ht N.perm (N.simple a hp pi) (N.simple a hx xj)
    (N.diff pi xj px) (N.diff pi yk py) (N.diff xj yk xy) ei ej ek (N.simple u hz zw) ?_ ?_ ?_
  · exact Ne.symm (mt (N.incidence a zw).mpr (hz.elsewhere hp.2.1.ge lr.symm))
  · rw [ew]
    exact mt (N.incidence u pi).mpr (hp.elsewhere hz.2.1.ge lr)
  rw [ew]
  exact mt (N.incidence u xj).mpr (hx.elsewhere hz.2.1.ge lr)

end Small

end OddSecants
