import CyclicCap

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


variable {I F : Type*} [Field F] [Fintype F] [Fintype I]

theorem sum_pencil (v : I → F × F) (p : F × F) :
    ∑ l, mark l p * weight v l =
      Fintype.card I + (Fintype.card F : ℤ) * ∑ i, (if p = v i then (1:ℤ) else 0) := by
  simp_rw [weight_eq,mul_sum]
  rw [sum_comm]
  simp_rw [mark_pair,sum_add_distrib,← mul_sum]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem large_line (v : I → F × F) {r : ℕ}
    (size : Fintype.card I = Fintype.card F * r)
    (nd : ¬ Fintype.card F ∣ r) : ∃ l, r < (affThrough v l).card := by
  by_contra! h
  have le (l : AffLine F) (_ : l ∈ univ) : weight v l ≤ (r:ℤ) :=
    Int.ofNat_le.mpr (h l)
  have eq : ∑ l, weight v l = ∑ _ : AffLine F, (r:ℤ) := by
    rw [first_moment,size,sum_const,card_univ,Fintype.card_prod,Fintype.card_option,nsmul_eq_mul]
    push_cast
    ring
  have H (l : AffLine F) := (sum_eq_sum_iff_of_le le).mp eq l (mem_univ _)
  let p : F × F := (0,0)
  have z := sum_pencil v p
  simp_rw [H] at z
  rw [← sum_mul,mark_pencil,size,sum_boole] at z
  push_cast at z
  apply nd
  refine ⟨(univ.filter (fun i => p = v i)).card,?_⟩
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul]
  linarith

omit [Field F] [Fintype I] in
theorem fibre_large {s : Finset I} (u : I → F)
    (h : 4*Fintype.card F < s.card) :
    ∃ x, 4 < (s.filter (fun i => u i = x)).card := by
  by_contra! m
  have le : ∑ x, (s.filter (fun i => u i = x)).card ≤ ∑ _ : F, 4 :=
    sum_le_sum fun x _ => m x
  rw [← card_eq_sum_card_fiberwise (f:=u) (s:=s) (t:=univ) (fun _ _ => mem_univ _),
    sum_const,card_univ,smul_eq_mul] at le
  omega

end CyclicTriples
