import RowDef

namespace RowPacking

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
open Finset

def Safe (G A : Finset Point) : Prop :=
  ∀ T ⊆ G ∪ A, Flat T → T ⊆ G ∨ T.card ≤ 2

def Bounded (G : Finset Point) : Prop :=
  ∀ T ⊆ G, Flat T → T.card ≤ 2

theorem bounded_restrict {U G : Finset Point} (h : Bounded U) (hg : G ⊆ U) :
    Bounded G :=
  fun _ ht hf => h _ (ht.trans hg) hf

theorem bounded_enlarge {G S A : Finset Point} (h : Safe G A)
    (hk : S ⊆ G) (hs : Bounded S) (hd : Disjoint G A) :
    Bounded (S ∪ A) ∧ (S ∪ A).card = S.card + A.card := by
  refine ⟨?_,card_union_of_disjoint (Disjoint.mono_left hk hd)⟩
  intro T ht hf
  have hu := h T (ht.trans (union_subset_union hk (Subset.refl _))) hf
  rcases hu with a|b
  · apply hs T _ hf
    intro p hp
    exact (mem_union.mp (ht hp)).resolve_right (fun hp' => disjoint_left.mp hd (a hp) hp')
  · exact b

def extendMass (G A : Finset Point) (w : Point → ℝ) (p : Point) : ℝ :=
  if p ∈ G then w p else if p ∈ A then 1 else 0

theorem unchanged {G A T : Finset Point} (w : Point → ℝ) (ht : T ⊆ G) :
    (∑ i ∈ T, extendMass G A w i) = ∑ i ∈ T, w i :=
  sum_congr rfl (fun _ hi => if_pos (ht hi))

theorem relocate {G A U : Finset Point} (w : Point → ℝ) :
    (∑ i ∈ U, extendMass G A w i) =
      ∑ i ∈ U ∩ (G ∪ A), extendMass G A w i := by
  refine (sum_subset inter_subset_left ?_).symm
  intro i hi hn
  have hm : i ∉ G ∪ A := fun h => hn (mem_inter.mpr ⟨hi,h⟩)
  simp only [mem_union,not_or] at hm
  simp [extendMass,hm.1,hm.2]

theorem extended_box {G A : Finset Point} {w : Point → ℝ} (hw : Feasible G w)
    (p : Point) : 0 ≤ extendMass G A w p ∧ extendMass G A w p ≤ 1 := by
  by_cases h : p ∈ G
  · simpa [extendMass,h] using hw.1 p h
  · simp [extendMass,h]
    split <;> norm_num

theorem full_lp {G A U : Finset Point} {w : Point → ℝ} (hw : Feasible G w)
    (h : Safe G A) : Feasible U (extendMass G A w) := by
  refine ⟨fun p _ => extended_box hw p,?_⟩
  intro T _ hf
  rw [relocate]
  have hf' : Flat (T ∩ (G ∪ A)) := by
    intro a ha b hb c hc
    exact hf a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 c (mem_inter.mp hc).1
  rcases h _ inter_subset_right hf' with hG|hC
  · rw [unchanged w hG]
    exact hw.2 _ hG hf'
  · calc
      _ ≤ ∑ _i ∈ T ∩ (G ∪ A), (1:ℝ) := sum_le_sum (fun i _ => (extended_box hw i).2)
      _ ≤ 2 := by simp; exact_mod_cast hC

theorem shifted {G A U : Finset Point} (w : Point → ℝ)
    (h : G ∪ A ⊆ U) (hd : Disjoint G A) :
    (∑ i ∈ U, extendMass G A w i) = (∑ i ∈ G, w i) + (A.card : ℝ) := by
  have ha : (∑ i ∈ A, extendMass G A w i) = ∑ _i ∈ A, (1:ℝ) := by
    refine sum_congr rfl ?_
    intro i hi
    have hg : i ∉ G := fun hm => disjoint_left.mp hd hm hi
    simp [extendMass,hg,hi]
  rw [relocate,inter_eq_right.mpr h,sum_union hd,ha,unchanged w (Subset.refl G)]
  simp

end RowPacking
