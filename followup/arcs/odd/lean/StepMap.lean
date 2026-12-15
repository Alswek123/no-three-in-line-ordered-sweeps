import StepAffine

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}

theorem vacant {d : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (S : Finset (PG F)) (sz : S.card ≤ Fintype.card F+1+d)
    (ho : (oddSecants S).card ≤ 2*d*(Fintype.card F+1) + d*d) :
    ∃ l, multiplicity S l = 0 := by
  by_contra! all
  have e : 2 * Fintype.card (PG F) ≤ (∑ l,multiplicity S l) + (oddSecants S).card := by
    rw [oddSecants,card_filter,← sum_add_distrib]
    refine le_trans (b := ∑ _ : PG F,(2:ℕ)) (by simp [mul_comm]) ?_
    apply sum_le_sum
    intro l _
    have pos := all l
    by_cases h : multiplicity S l = 1
    · simp [h]
    omega
  rw [pg_card] at e
  have b := total_bound S
  have f := wide_le hd hq
  nlinarith [Nat.mul_le_mul_right (Fintype.card F+1) f,
    Nat.mul_le_mul_right (Fintype.card F+1) sz,Nat.mul_le_mul_left d f]

theorem broad_map {a d : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (ha : 1 ≤ a) (had : a ≤ d)
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (sz : S.card = Fintype.card F+1+a)
    (ho : Budget d (Fintype.card F) a (oddSecants S).card) :
    ∃ T : Projectivity F, (S.image T.act).card ≤
      (conic F ∩ (S.image T.act)).card + (18*width d+3) := by
  unfold Budget at ho
  obtain ⟨n,hn⟩ := vacant hd hq S (by omega) (by omega)
  have hf (i : S) : ∃ v : F × F,(forward n).act i.val = .inl v := by
    apply finite_chart
    intro hi
    have pos : 0 < multiplicity S n := card_pos.mpr ⟨i.val,mem_filter.mpr ⟨i.property,hi⟩⟩
    omega
  choose v hv using hf
  have inj : Function.Injective v := by
    intro i j e
    apply Subtype.ext
    apply (forward n).act_inj
    rw [hv,hv,e]
  have hs : (affOdd v).card ≤ (oddSecants S).card := by
    refine card_le_card_of_injOn ((pull n).act ∘ affine) ?_
      ((pull n).act_inj.comp affine_inj).injOn
    intro l hl
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Function.comp_apply,in_chart S n v hv]
    exact (mem_filter.mp hl).2
  obtain ⟨U,C,hC,hi⟩ := broad_parabola hd hq ha h v inj (by rw [Fintype.card_coe,sz]) (by unfold Budget;omega)
  let T := U.after (Projectivity.chartMap n)
  refine ⟨T,?_⟩
  rw [card_image_of_injective _ T.act_inj]
  rw [Fintype.card_coe] at hC
  refine hC.trans (Nat.add_le_add_right ?_ _)
  refine card_le_card_of_injOn (fun i : S => T.act i.val) ?_
    (T.act_inj.comp Subtype.val_injective).injOn
  intro i hI
  refine mem_inter.mpr ⟨?_,mem_image_of_mem _ i.property⟩
  change T.act i.val ∈ _
  rw [show T = U.after (Projectivity.chartMap n) from rfl,U.after_act]
  change U.act ((forward n).act i.val) ∈ _
  rw [hv]
  exact hi i hI
end Larger.Inverse

end OddSecants
