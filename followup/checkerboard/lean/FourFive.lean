import SmallSides
namespace Rectangle
open Finset Prellberg Board
noncomputable section

variable {S : Finset Pt} {e : ℤ}

private def ck (x y : ℤ) : ℕ := if x=y then 1 else 0

private lemma ck_sum {L : Pt → ℤ} (h : bounded S L) (t : ℤ) :
    (∑ b ∈ S, ck (L b) t) ≤ 2 := by
  simp only [ck,sum_boole,Nat.cast_id]
  exact (show (S.filter (fun b => L b = t)).card ≤ 2 from h t)

private lemma sheet : ∀ x ∈ Ico (0:ℤ) 4, ∀ y ∈ Ico (0:ℤ) 5, (x+y)%2=0 →
    3 ≤ ck x 0 + 2*ck x 2 + ck x 3 + ck (x+y) 2 + 2*ck (x+y) 4 +
         ck (x-y) (-2) + 2*ck (x-y) 0 := by
  decide +kernel

private lemma by_sheet (b : inside 4 5 0 S) (k : lines S) : S.card ≤ 6 := by
  have s : (∑ _ ∈ S, 3) ≤ ∑ u ∈ S, (ck u.1 0 + 2*ck u.1 2 + ck u.1 3 +
      ck (plus u) 2 + 2*ck (plus u) 4 + ck (minus u) (-2) + 2*ck (minus u) 0) := by
    apply sum_le_sum
    intro u hu
    obtain ⟨x,y,z,w,v⟩ := b u hu
    exact sheet _ (mem_Ico.mpr ⟨x,y⟩) _ (mem_Ico.mpr ⟨z,w⟩) v
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at s
  have a := ck_sum k.1 0
  have b' := ck_sum k.1 2
  have c := ck_sum k.1 3
  have d := ck_sum k.2.2.1 2
  have e' := ck_sum k.2.2.1 4
  have f := ck_sum k.2.2.2 (-2)
  have g := ck_sum k.2.2.2 0
  omega

def mirror (u : Pt) : Pt := (3-u.1,u.2)

lemma four_by_five (he : e=0 ∨ e=1) (h : inside 4 5 e S) (k : lines S) : S.card ≤ 6 := by
  rcases he with rfl|rfl
  · exact by_sheet h k
  have a : inside 4 5 0 (S.image mirror) := by
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    have := h w hw
    simp only [mirror]
    omega
  have t : lines (S.image mirror) := by
    refine ⟨transfer (Subset.refl S) k.1 ?_,transfer (Subset.refl S) k.2.1 ?_,
      transfer (Subset.refl S) k.2.2.2 ?_, transfer (Subset.refl S) k.2.2.1 ?_⟩ <;>
      intro u _ v _ m <;> simp only [mirror,plus,minus] at m ⊢ <;> omega
  have d := by_sheet a t
  rw [card_image_of_injective _ (show Function.Injective mirror by
    intro u v eq
    simp only [mirror,Prod.mk.injEq] at eq
    exact Prod.ext (by omega) eq.2)] at d
  exact d

lemma five_cap (h : inside 5 5 1 S) (k : lines S) : S.card ≤ 8 := by
  let L : Finset ℤ := {1,3,5,7}
  have a : (S.image plus) ⊆ L := by
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    have := h w hw
    simp only [L,mem_insert,mem_singleton,plus]
    omega
  exact (card_le_mul_card_image (f:=plus) S 2 (fun i _ => k.2.2.1 i)).trans
    ((Nat.mul_le_mul_left 2 (card_le_card a)).trans (show 2*L.card ≤ 8 by decide +kernel))

#print axioms four_by_five
end
end Rectangle
