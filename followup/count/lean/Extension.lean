import SparseProblem
import TriangleBound

open Finset
noncomputable section
namespace Reveal

@[simp] theorem mem_inside {n k : ℕ} {T U : Finset (Site n)} :
    T ∈ inside U k ↔ T ⊆ U ∧ T.card = k ∧ legalSet T := by
  simp [inside]

namespace Sparse

variable {n k : ℕ} {T : Finset (Site n)} {x : Site n}

theorem safe_subset {U : Finset (Site n)} (h : legalSet T) (sub : U ⊆ T) :
    legalSet U := by
  intro r hr a ha b hb
  exact h r (sub hr) a (sub ha) b (sub hb)

theorem new_triple (hs : legalSet T) (h : ¬ legalSet (insert x T)) :
    ∃ a ∈ T, ∃ b ∈ T, (x,a,b) ∈ triangles n := by
  unfold legalSet at h
  push_neg at h
  obtain ⟨r,hr,a,ha,b,hb,ra,rb,ab,f⟩ := h
  rcases mem_insert.mp hr with rfl | ht
  · exact ⟨a,mem_of_mem_insert_of_ne ha ra.symm,b,mem_of_mem_insert_of_ne hb rb.symm,
      isTriangle.mpr ⟨ra,rb,ab,f⟩⟩
  rcases mem_insert.mp ha with rfl | ha'
  · refine ⟨r,ht,b,mem_of_mem_insert_of_ne hb ab.symm,
      isTriangle.mpr ⟨ra.symm,ab,rb,?_⟩⟩
    unfold flat
    linear_combination -f
  rcases mem_insert.mp hb with rfl | hb'
  · refine ⟨r,ht,a,ha',isTriangle.mpr ⟨rb.symm,ab.symm,ra,?_⟩⟩
    unfold flat
    linear_combination f
  exact False.elim (hs r ht a ha' b hb' ra rb ab f)

def attempts (U : Finset (Site n)) (k : ℕ) : Finset (Finset (Site n) × Site n) :=
  ((inside U k).sigma fun T => U \ T).image (fun p => (p.1,p.2))

def good (U : Finset (Site n)) (k : ℕ) : Finset (Finset (Site n) × Site n) :=
  ((inside U (k+1)).sigma fun T => T).image (fun p => (p.1.erase p.2,p.2))

def spoil (U : Finset (Site n)) (k : ℕ) : Finset (Finset (Site n) × Site n) :=
  if 2 ≤ k then
    ((triangles n) ×ˢ inside U (k-2)).image fun p =>
      (insert p.1.2.1 (insert p.1.2.2 p.2),p.1.1)
  else ∅

theorem attempt_count (U : Finset (Site n)) (k : ℕ) :
    (attempts U k).card = (inside U k).card * (U.card-k) := by
  unfold attempts
  rw [card_image_of_injOn,card_sigma]
  · have h (T) (ht : T ∈ inside U k) :
        ((U \ T) : Finset (Site n)).card = U.card-k := by
      rw [card_sdiff (mem_inside.mp ht).1,(mem_inside.mp ht).2.1]
    rw [sum_congr rfl h,sum_const,smul_eq_mul]
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    rfl

theorem good_bound (U : Finset (Site n)) (k : ℕ) :
    (good U k).card ≤ (inside U (k+1)).card * (k+1) := by
  refine card_image_le.trans ?_
  rw [card_sigma]
  have h (T) (ht : T ∈ inside U (k+1)) : T.card = k+1 := (mem_inside.mp ht).2.1
  rw [sum_congr rfl h,sum_const,smul_eq_mul]

theorem into_union (U : Finset (Site n)) (k : ℕ) :
    attempts U k ⊆ good U k ∪ spoil U k := by
  intro p hp
  obtain ⟨⟨T,x⟩,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨ha,hx⟩ := mem_sigma.mp ht
  obtain ⟨hu,hc,hs⟩ := mem_inside.mp ha
  have nx : x ∉ T := (mem_sdiff.mp hx).2
  rw [mem_union]
  by_cases hi : legalSet (insert x T)
  · left
    refine mem_image.mpr ⟨⟨insert x T,x⟩,mem_sigma.mpr ⟨mem_inside.mpr ⟨insert_subset (mem_sdiff.mp hx).1 hu,?_,hi⟩,
      mem_insert_self _ _⟩,?_⟩
    · rw [card_insert_of_not_mem nx,hc]
    · simp [nx]
  right
  obtain ⟨a,ha,b,hb,ht⟩ := new_triple hs hi
  have ne := (isTriangle.mp ht).2.2.1
  have hb' : b ∈ T.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
  have hk : 2 ≤ k := by
    have ht' := card_pos.mpr (show (T.erase a).Nonempty from ⟨b,hb'⟩)
    rw [card_erase_of_mem ha,hc] at ht'
    omega
  rw [spoil,if_pos hk]
  refine mem_image.mpr ⟨((x,a,b),(T.erase a).erase b),mem_product.mpr ⟨ht,
    mem_inside.mpr ⟨((erase_subset _ _).trans (erase_subset _ _)).trans hu,?_,
      safe_subset hs ((erase_subset _ _).trans (erase_subset _ _))⟩⟩,?_⟩
  · rw [card_erase_of_mem hb',card_erase_of_mem ha,hc]
    omega
  · simp only [insert_erase hb',insert_erase ha]

theorem extension (U : Finset (Site n)) (k : ℕ) :
    (inside U k).card * (U.card-k) ≤ (inside U (k+1)).card * (k+1) +
      (if 2 ≤ k then (triangles n).card * (inside U (k-2)).card else 0) := by
  rw [← attempt_count]
  refine (card_le_card (into_union U k)).trans (card_union_le _ _ |>.trans
    (Nat.add_le_add (good_bound U k) ?_))
  unfold spoil
  split
  · exact card_image_le.trans (card_product _ _).le
  · simp

end Sparse
end Reveal
