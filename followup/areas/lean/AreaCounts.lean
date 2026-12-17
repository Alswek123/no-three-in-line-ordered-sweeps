import AreaPencil

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable [Fintype I] [Field F] [Fintype F] {v : I → F × F}

def twos (v : I → F × F) := (univ : Finset (AffLine F)).filter
  (fun l => (affThrough v l).card = 2)

def load2 (v : I → F × F) (i : I) := (twos v).filter (fun l => i ∈ affThrough v l)

theorem load2_sum (v : I → F × F) : ∑ i, (load2 v i).card = (twos v).card * 2 := by
  have w (i : I) : (load2 v i).card = ∑ l ∈ twos v, if i ∈ affThrough v l then 1 else 0 := by
    simp only [load2,sum_boole,Nat.cast_id]
  simp_rw [w]
  rw [sum_comm]
  have u (l : AffLine F) (hl : l ∈ twos v) :
      (∑ i, if i ∈ affThrough v l then 1 else 0 : ℕ) = 2 := by
    simpa only [sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter] using (mem_filter.mp hl).2
  rw [sum_congr rfl u,sum_const,smul_eq_mul]

theorem fiber_energy [Fintype K] (f : I → K) :
    ∑ i, (fiber f (f i)).card = ∑ x, (fiber f x).card^2 := by
  have h (x : K) : ∑ i ∈ fiber f x, (fiber f (f i)).card = (fiber f x).card^2 := by
    rw [sum_congr rfl (g:=fun _ => (fiber f x).card) (fun i hi => by
      rw [show f i = x from mem_fiber.mp hi]),sum_const,smul_eq_mul,sq]
  rw [← sum_congr rfl (fun x _ => h x)]
  exact (sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=f)
    (fun _ _ => mem_univ _) (fun i => (fiber f (f i)).card)).symm

theorem many_twos [Fintype K] (f : I → K)
    (h : ∀ i, (fiber f (f i)).card ≤ 1+(load2 v i).card) :
    Fintype.card I ≤ Fintype.card K + (twos v).card := by
  have a := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [fiber_energy,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,load2_sum] at a
  have d (x : K) : 3 * (fiber f x).card ≤ (fiber f x).card^2 + 2 := by
    let r := (fiber f x).card
    change 3*r ≤ r^2+2
    have m : r ≤ 1 ∨ 2 ≤ r := by omega
    rcases m with m|m
    · interval_cases r <;> norm_num
    nlinarith
  have b := sum_le_sum (s:=univ) (fun x _ => d x)
  rw [← mul_sum,total,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at b
  omega

theorem two_mod_three (h : ∀ l, (affThrough v l).card ≤ 4) :
    (∑ l, weight v l ^ 2) - (∑ l, weight v l) ≡ 2 * (twos v).card [ZMOD 3] := by
  have hw (l : AffLine F) : weight v l ^ 2 - weight v l ≡
      (if (affThrough v l).card = 2 then (2:ℤ) else 0) [ZMOD 3] := by
    unfold weight
    have u := h l
    interval_cases (affThrough v l).card <;> decide
  rw [← sum_sub_distrib]
  have e := dvd_sum (s:=univ) (fun i _ => Int.modEq_iff_dvd.mp (hw i))
  rw [sum_sub_distrib] at e
  have hu := Int.modEq_iff_dvd.mpr e
  simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_comm (2:ℤ),twos] using hu

end LatticeAreas
