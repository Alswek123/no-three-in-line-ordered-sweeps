import ArcLevels

/-! Summing the two axial spacing discounts. -/
noncomputable section
open Finset
namespace ArcLift

variable {α β : Type} [DecidableEq β] {U T : Finset α} {f : α → β}

def CapTwo (S : Finset α) (g : α → β) := ∀ t, (fiber S g t).card ≤ 2

lemma CapTwo.subset (cap : CapTwo U f) (sub : T ⊆ U) :
    CapTwo T f := fun t => (card_le_card (filter_subset_filter _ sub)).trans (cap t)

lemma sum_limited (cap : CapTwo U f) (R : Finset β) (maps : ∀ i ∈ U, f i ∈ R)
    (w : β → ℝ) (hn : ∀ t, 0 ≤ w t) :
    ∑ i ∈ U, w (f i) ≤ 2*∑ t ∈ R, w t := by
  rw [← sum_fiberwise_of_maps_to maps (fun i => w (f i)),mul_sum]
  refine sum_le_sum ?_
  intro t _
  have ht : ∑ i ∈ U.filter (fun i => f i = t), w (f i) =
      ∑ _i ∈ U.filter (fun i => f i = t), w t :=
    sum_congr rfl fun i hi => congrArg w (mem_filter.mp hi).2
  rw [ht,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (show ((fiber U f t).card:ℝ) ≤ 2 by exact_mod_cast cap t) (hn t)

variable {p n : ℕ} [Fact p.Prime] {g : α → ℕ}

def residue (p : ℕ) (g : α → ℕ) (x : α) : ZMod p := g x

lemma cap_block {a : ZMod p} (bound : ∀ x ∈ U, g x < n) (cap : CapTwo U g) :
    ((fiber U (residue p g) a).card:ℝ) ≤
      2*(((n/p:ℕ):ℝ)+if a.val < n%p then 1 else 0) := by
  let V := fiber U (residue p g) a
  have maps : ∀ x ∈ V, g x ∈ levels p n a := by
    intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (bound x h),e⟩
  have hc : CapTwo V g := cap.subset (filter_subset _ _)
  have data := sum_limited hc (levels p n a) maps (fun _ => 1) (by intros; norm_num)
  simpa [V,levels_card] using data

lemma long_blocks (bound : ∀ x ∈ U, g x < n) (cap : CapTwo U g) :
    (((U.image (residue p g)).filter (fun i =>
      2*((n/p:ℕ):ℝ) < (fiber U (residue p g) i).card)).card:ℝ) ≤ (n%p:ℕ) := by
  have e : ∀ a ∈ (U.image (residue p g)).filter (fun i =>
      2*((n/p:ℕ):ℝ) < (fiber U (residue p g) i).card), a.val < n%p := by
    intro a ha
    have t := (mem_filter.mp ha).2
    by_contra! h
    have le := cap_block (a:=a) bound cap
    rw [if_neg (not_lt.mpr h)] at le
    linarith only [le,t]
  have le := card_le_card_of_injOn ZMod.val
    (fun a h => mem_range.mpr (e a h)) (fun a _ b _ h => ZMod.val_injective _ h)
  rw [card_range] at le
  exact_mod_cast le

lemma axial_cost (bound : ∀ x ∈ U, g x < n) (cap : CapTwo U g) :
    6*(∑ x ∈ U, (centered p n (g x))^2) ≤ (p:ℝ)*(n/(p:ℝ))^3-
      ((p:ℝ)-(U.image (residue p g)).card)*(((n/p:ℕ):ℝ)^3-(n/p:ℕ)) := by
  let R := U.image (residue p g)
  let H : ℝ := ((n/p:ℕ):ℝ)^3-(n/p:ℕ)
  have local' (a : ZMod p) :
      6*(∑ x ∈ fiber U (residue p g) a, (centered p n (g x))^2) +
      (1-flag R a)*H ≤ 12*(∑ i ∈ levels p n a, (centered p n i)^2) := by
    by_cases ha : a ∈ R
    · rw [flag,if_pos ha,sub_self,zero_mul,add_zero]
      have hc : CapTwo (fiber U (residue p g) a) g := cap.subset (filter_subset _ _)
      have maps : ∀ x ∈ fiber U (residue p g) a, g x ∈ levels p n a := by
        intro x hx
        obtain ⟨h,e⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_range.mpr (bound x h),e⟩
      have b := sum_limited hc (levels p n a) maps (fun i => (centered p n i)^2)
        (fun _ => sq_nonneg _)
      linarith only [b]
    · have empty : fiber U (residue p g) a = ∅ := by
        apply eq_empty_of_forall_not_mem
        intro x hx
        exact ha (mem_image.mpr ⟨x,mem_filter.mp hx⟩)
      rw [empty,sum_empty,mul_zero,zero_add,flag,if_neg ha,sub_zero,one_mul]
      exact vacant n a
  have s := sum_le_sum (s:=univ) (fun a _ => local' a)
  rw [sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,flag_sum (subset_univ R),
    sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card,← mul_sum] at s
  unfold levels fiber at s
  rw [sum_fiberwise,sum_fiberwise] at s
  exact le_sub_iff_add_le.mpr (s.trans (full_moment n))

end ArcLift
