import AreaBase

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable [Fintype I] [Field F]
def cut (v : I → F × F) (O : F × F) (d : Option F) : Finset I :=
  affThrough v (d,intercept d O)

theorem mem_cut {v : I → F × F} {O : F × F} {i : I} {d : Option F} :
    i ∈ cut v O d ↔ intercept d (v i) = intercept d O := by
  exact mem_aff

theorem on_cut {v : I → F × F} {O : F × F} {i : I} (h : v i = O) (d : Option F) :
    i ∈ cut v O d := mem_cut.mpr (congrArg (intercept d) h)

variable [Fintype F]

theorem sum_cut (v : I → F × F) (O : F × F) :
    ∑ d, (cut v O d).card = Fintype.card I + Fintype.card F * (fiber v O).card := by
  have hc (d : Option F) :
      (cut v O d).card = ∑ i, if intercept d (v i) = intercept d O then 1 else 0 := by
    simp only [cut,affThrough,sum_boole,Nat.cast_id]
  have hx (i : I) :
      (∑ d, if intercept d (v i) = intercept d O then 1 else 0 : ℕ) =
        1 + Fintype.card F * (if v i = O then 1 else 0) := by
    by_cases h : v i = O
    · simp [h,Fintype.card_option,Nat.add_comm]
    have e (d : Option F) : intercept d (v i) = intercept d O ↔ d = Oval.dir (v i) O := by
      refine ⟨fun a => ?_,fun a => a.symm ▸ Oval.dir_spec _ _⟩
      exact Oval.dir_unique h d a
    simp [e,h]
  simp_rw [hc]
  rw [sum_comm]
  simp_rw [hx]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one,sum_boole,fiber,Nat.cast_id]
  congr 3
  ext
  simp

theorem pencil_loss {v : I → F × F} {O : F × F}
    (h : ∀ d, (cut v O d).card ≤ t) :
    (∑ d, (t - (cut v O d).card)) + (Fintype.card I + Fintype.card F * (fiber v O).card)
      = (Fintype.card F+1) * t := by
  rw [← sum_cut,← sum_add_distrib]
  simp_rw [fun d => Nat.sub_add_cancel (h d)]
  rw [sum_const,card_univ,Fintype.card_option,smul_eq_mul]

theorem fiber_at_least_two {v : I → K} {i j : I} (ij : i ≠ j) (e : v i = v j) :
    2 ≤ (fiber v (v i)).card := by
  apply one_lt_card.mpr
  exact ⟨i,mem_fiber.mpr rfl,j,mem_fiber.mpr e.symm,ij⟩

theorem pencil_two {v : I → F × F} {i j : I}
    (h : ∀ d, (cut v (v i) d).card ≤ t)
    (ij : i ≠ j) (e : v i = v j)
    (d : Option F) (few : (cut v (v i) d).card ≤ 2) :
    Fintype.card I + Fintype.card F * 2 ≤ Fintype.card F * t + 2 := by
  have a := pencil_loss h
  have b := single_le_sum (s:=univ) (f:=fun x => t - (cut v (v i) x).card)
    (fun _ _ => Nat.zero_le _) (mem_univ d)
  dsimp only at b
  have c := Nat.mul_le_mul_left (Fintype.card F) (fiber_at_least_two ij e)
  rw [Nat.add_mul,one_mul] at a
  omega

end LatticeAreas
