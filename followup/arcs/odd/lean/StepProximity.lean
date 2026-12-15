import StepMap
import StepPolarity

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

theorem enlarge_le (h : A ⊆ B) :
    (oddSecants B).card ≤ (oddSecants A).card+(B.card-A.card)*(Fintype.card F+1) := by
  have e : A ∆ (B \ A) = B := by
    ext p
    simp only [mem_symmDiff,mem_sdiff]
    have hh : p ∈ A → p ∈ B := fun t => h t
    tauto
  simpa only [e,card_sdiff h] using smooth A (B \ A)

theorem near {d : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (l : Fintype.card F+3 ≤ S.card+d) (u : S.card ≤ Fintype.card F+1+d)
    (ho : (oddSecants S).card ≤ (d+1)*(Fintype.card F+1)) :
    ∃ T : Projectivity F, (conic F ∆ S.image T.act).card ≤ 73*d := by
  let q := Fintype.card F
  let a := max 1 (S.card-(q+1))
  have le := wide_le hd hq
  have ha : 1 ≤ a := le_max_left ..
  have had : a ≤ d := by unfold a q;omega
  have uz : S.card ≤ q+1+a := by unfold a;omega
  have hm : a=1 ∨ S.card=q+1+a := by unfold a;omega
  have big : q+1+a ≤ (univ : Finset (PG F)).card := by
    rw [card_univ,pg_card]
    unfold q
    nlinarith
  obtain ⟨R,sr,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) uz big
  have b : Budget d q a (oddSecants R).card := by
    have t := enlarge_le sr
    rw [sz] at t
    exact le_trans (Nat.add_le_add_right t _) (budget hd hq ha had l hm ho)
  obtain ⟨T,ht⟩ := broad_map hd hq ha had h R sz b
  refine ⟨T,?_⟩
  have inc : S.image T.act \ conic F ⊆ R.image T.act \ conic F :=
    sdiff_subset_sdiff (image_mono T.act sr) (Subset.refl _)
  have count := card_le_card inc
  have i := card_sdiff_add_card_inter (S.image T.act) (conic F)
  have j := card_sdiff_add_card_inter (R.image T.act) (conic F)
  rw [inter_comm (image _ S)] at i
  rw [inter_comm (image _ R)] at j
  have e := delta_size (conic F) (S.image T.act)
  rw [conic_size] at e
  have ct := card_image_of_injective S T.act_inj
  unfold width at ht
  omega

end Larger.Inverse

end OddSecants
