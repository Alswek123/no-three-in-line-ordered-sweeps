import Mathlib.Algebra.BigOperators.Ring.Finset
import ArcCounting

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
variable (E : I → I → I → Prop) (L : I → Finset C) (d : C)

lemma seeds_count (rot : Rotate E) (dif : Distinct E) {s : Finset I} {v : I}
    (hv : v ∉ s) : (configs E L d s).card * (L v).card ≤
      (configs E L d (insert v s)).card + (forbidden E L d s v).card := by
  have h : (seeds E L d s v \ forbidden E L d s v).card ≤
      (configs E L d (insert v s)).card := by
    apply card_le_card_of_injOn (extend v)
    · exact fun z hz => extend_config E L d rot dif hz
    · exact fun z u y w => extend_inj E L d hv (mem_sdiff.mp u).1 (mem_sdiff.mp w).1
  rw [←card_product]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right h _)

theorem growth {T : Finset I} {b : ℕ} (rot : Rotate E) (dif : Distinct E)
    (pos : 0 < b) (size : ∀ i ∈ T, 2*b ≤ (L i).card)
    (deg : ∀ i ∈ T, (links E T i).card ≤ b^2)
    (s : Finset I) (hs : s ⊆ T) (v : I) (hv : v ∈ T) (hn : v ∉ s) :
    b * (configs E L d s).card ≤ (configs E L d (insert v s)).card := by
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    have one : ∀ p ∈ links E s v, b * (clash E L d s v p).card ≤ (configs E L d s).card := by
      rintro ⟨i,j⟩ h
      obtain ⟨⟨hi,_⟩,e⟩ := (links_iff E).mp h
      have le := ih _ (erase_ssubset hi) ((erase_subset i s).trans hs) i
        (hs hi) (by simp)
      rw [insert_erase hi] at le
      exact (Nat.mul_le_mul_left b (clash_card E L d (dif _ _ _ e).2.2)).trans le
    have bad : (forbidden E L d s v).card ≤ b * (configs E L d s).card := by
      apply Nat.le_of_mul_le_mul_left _ pos
      calc
        _ ≤ b * ∑ p ∈ links E s v, (clash E L d s v p).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ p ∈ links E s v, b * (clash E L d s v p).card := mul_sum ..
        _ ≤ ∑ _ ∈ links E s v, (configs E L d s).card := sum_le_sum one
        _ = (links E s v).card * (configs E L d s).card := by rw [sum_const]; rfl
        _ ≤ b^2 * (configs E L d s).card :=
          Nat.mul_le_mul_right _ ((card_le_card (links_mono E hs v)).trans (deg v hv))
        _ = _ := by ring
    have le := (Nat.mul_le_mul_left _ (size v hv)).trans (seeds_count E L d rot dif hn)
    nlinarith

include d in
theorem reserve_colour {T : Finset I} {b : ℕ} (rot : Rotate E) (dif : Distinct E)
    (pos : 0 < b) (size : ∀ i ∈ T, 2*b ≤ (L i).card)
    (deg : ∀ i ∈ T, (links E T i).card ≤ b^2) :
    ∃ f, Good E L T f := by
  have pos_all : ∀ s : Finset I, s ⊆ T → 0 < (configs E L d s).card := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      apply card_pos.mpr
      exact ⟨fun _ => d, (config_iff E L d).mpr (by simp [Good])⟩
    | insert i s hn ih =>
      have sub : s ⊆ T := (subset_insert i s).trans hs
      exact lt_of_lt_of_le (Nat.mul_pos pos (ih sub))
        (growth E L d rot dif pos size deg s sub i (hs (mem_insert_self ..)) hn)
  obtain ⟨f,hf⟩ := card_pos.mp (pos_all T (Subset.refl T))
  exact ⟨f,((config_iff E L d).mp hf).1⟩

end
end ArcColour
