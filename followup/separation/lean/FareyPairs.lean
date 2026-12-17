import FareyBase

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

private def place (H K A : ℕ) :=
  box H ×ˢ Ico (-2*(K:ℤ)) (3*K) ×ˢ Ico (-(A:ℤ)) (A:ℤ)

private theorem place_card (H K A : ℕ) :
    (place H K A).card = H*(160*A*H*K) := by
  have h1 : (3*(K:ℤ) - -2*K).toNat = 5*K := by omega
  have h2 : ((A:ℤ) - -A).toNat = 2*A := by omega
  simp only [place, card_product, box_card, Int.card_Ico, h1, h2]
  ring

private def tag (a : (Vec × Vec) × ℕ) : Vec × ℤ × ℤ :=
  (a.1.1, focus a.1.1 a.1.2 + a.2, det a.1.1 a.1.2)

theorem couples_first {H K A : ℕ} (hH : 0 < H) (h : H ≤ K) :
    (couples H K A).card ≤ 160*A*H*K := by
  let S := couples H K A ×ˢ range H
  have sub : ∀ x ∈ S, tag x ∈ place H K A := by
    rintro ⟨⟨v,w⟩,i⟩ h0
    change ((v,w),i) ∈ couples H K A ×ˢ range H at h0
    rw [ mem_product, couples_iff, mem_range] at h0
    rcases h0 with ⟨⟨⟨hv,hw⟩,_,_,_,_,ha⟩,hi⟩
    rw [box_iff] at hw
    unfold apart at ha
    simp only [tag, place, mem_product, mem_Ico]
    refine ⟨hv,?_,by omega⟩
    unfold focus
    split <;> omega
  have inj : Set.InjOn tag (↑S) := by
    rintro ⟨⟨v,w⟩,i⟩ hx ⟨⟨q,z⟩,j⟩ hy hz
    change ((v,w),i) ∈ couples H K A ×ˢ range H at hx
    change ((q,z),j) ∈ couples H K A ×ˢ range H at hy
    rw [mem_product,couples_iff,mem_range] at hx hy
    simp only [tag, Prod.mk.injEq] at hz
    rcases hz with ⟨rfl,ha,hb⟩
    obtain ⟨rfl,rfl⟩ := count_inj hH hx.1.2.1 hx.1.2.2.2.1 hx.2 hy.2 ha hb
    rfl
  have h0 := card_le_card_of_injOn tag sub inj
  rw [show S = couples H K A ×ˢ range H from rfl, card_product, card_range, mul_comm,
      place_card] at h0
  exact Nat.le_of_mul_le_mul_left h0 hH

theorem couples_bound {H K A : ℕ} (hH : 0 < H) (hK : 0 < K) :
    (couples H K A).card ≤ 160*A*H*K := by
  rcases le_total H K with h | h
  · exact couples_first hH h
  have e : (couples H K A).card ≤ (couples K H A).card := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨v,w⟩ hw
      rw [couples_iff] at hw
      change (w,v) ∈ couples K H A
      rw [couples_iff, apart_swap]
      tauto
    · exact (Prod.swap_injective).injOn
  exact e.trans ((couples_first hK h).trans_eq (by ring))

end Separation
