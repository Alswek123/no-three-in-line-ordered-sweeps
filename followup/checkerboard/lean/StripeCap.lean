import ResidueBox
namespace Rectangle
open Finset
noncomputable section

variable {q p r : ℕ} {e : ℤ} {S : Finset Pt}

lemma family_cap {L : Pt → ℤ} (k : bounded S L) (V : Finset Pt) (W : Finset ℤ)
    (m : ∀ b ∈ V, ∀ w ∈ fibre p S b, L w ∈ W) :
    (∑ b ∈ V, wt p S b) ≤ 2*(W.card:ℝ) := by
  have a : (∑ b ∈ V, (fibre p S b).card) ≤ 2*W.card := by
    unfold fibre
    rw [sum_card_fiberwise_eq_card_filter]
    calc
      _ ≤ (S.filter (fun w => L w ∈ W)).card := by
        apply card_le_card
        intro w hw
        obtain ⟨hu,hv⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hu,m _ hv w (mem_filter.mpr ⟨hu,rfl⟩)⟩
      _ ≤ 2*W.card := by
        rw [← sum_card_fiberwise_eq_card_filter]
        exact le_trans (sum_le_card_nsmul _ _ 2 (fun i _ => k i)) (by simp [mul_comm])
  unfold wt
  exact_mod_cast a

lemma family_levels {L : Pt → ℤ} (k : bounded S L) (V : Finset Pt) (T : Finset ℤ)
    (i : ℤ) (m : ∀ b ∈ V, ∀ w ∈ fibre p S b, ∃ u ∈ T, L w=(p:ℤ)*u+i) :
    (∑ b ∈ V, wt p S b) ≤ 2*(T.card:ℝ) := by
  let W := T.image (fun u => (p:ℤ)*u+i)
  have small : W.card ≤ T.card := card_image_le
  refine le_trans (family_cap k V W ?_) (mul_le_mul_of_nonneg_left (by exact_mod_cast small) (by norm_num))
  intro b hb w hw
  obtain ⟨u,hu,eq⟩ := m b hb w hw
  exact mem_image.mpr ⟨u,hu,eq.symm⟩

lemma Setup.stripes (h : Setup q p r e S) :
    stripe q p r (blocks p S) (wt p S) Prod.fst ∧
    stripe q p r (blocks p S) (wt p S) Prod.snd := by
  have cnt (i : ℤ) :
      ((Ico (0:ℤ) (↑(q+extra r i):ℤ)).card:ℝ) = (q:ℝ)+extra r i := by
    rw [Int.card_Ico,sub_zero,Int.toNat_natCast,Nat.cast_add]
  refine ⟨⟨fun _ u => (h.block_mem u).1,?_⟩,⟨fun _ u => (h.block_mem u).2,?_⟩⟩
  · intro i _
    rw [← cnt i]
    apply family_levels h.cap.1 _ _ i
    intro b hb w hw
    have t : b.1=i := (mem_filter.mp hb).2
    rw [← t]
    have a := h.local_mem hw
    exact ⟨(quo p w).1,mem_Ico.mpr ⟨a.1,a.2.1⟩,(retrieve hw).1⟩
  · intro i _
    rw [← cnt i]
    apply family_levels h.cap.2.1 _ _ i
    intro b hb w hw
    have t : b.2=i := (mem_filter.mp hb).2
    rw [← t]
    have a := h.local_mem hw
    exact ⟨(quo p w).2,mem_Ico.mpr ⟨a.2.2.1,a.2.2.2.1⟩,(retrieve hw).2⟩

lemma Setup.charge (h : Setup q p r e S) {a c : ℝ}
    (aq : (q:ℝ)+1 ≤ a) (ac : c ≤ a) (hc : 0 ≤ c)
    (k : ∀ b ∈ blocks p S, wt p S b ≤ a+c*((extra r b.1:ℝ)+extra r b.2)) :
    (S.card:ℝ) ≤ ((blocks p S).card:ℝ)*a+2*c*r := by
  rw [← total_wt p]
  exact two_axes h.small.le aq ac hc h.stripes.1 h.stripes.2 k

#print axioms Setup.charge
end
end Rectangle
