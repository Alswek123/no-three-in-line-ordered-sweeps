import Pinned
import Lattice

/-! Deterministic repair of one sample in a family of caps. -/
namespace Planting

open Fifths Finset

variable {N j : ℕ} {x y z : Site} {T F C A : Finset Site}

def threats (N : ℕ) (T : Finset Site) : Finset (Site × Site) :=
  T.biUnion (pins N)

lemma threats_bound (t : T ⊆ board N) (p : N ≤ 2^j) :
    (threats N T).card ≤ T.card * ((j+1)*(108*N^2)) := by
  apply card_biUnion_le.trans
  simpa using (sum_le_sum (s:=T) fun z hz => pinned_bound (t hz) p)

lemma threat_distinct {e : Site × Site} (h : e ∈ threats N T) :
    e.1 ∈ board N ∧ e.2 ∈ board N ∧ e.2 ≠ e.1 := by
  obtain ⟨z,_,a⟩ := mem_biUnion.mp h
  obtain ⟨u,_,v,_⟩ := mem_filter.mp a
  exact ⟨(mem_product.mp u).1,(mem_product.mp u).2,v⟩

def repair (N : ℕ) (T F C : Finset Site) : Finset Site :=
  C \ ((shadow N T ∪ F) ∪ ((threats N T ∩ (C ×ˢ C)).image Prod.fst))

lemma repair_mem (h : x ∈ repair N T F C) :
    x ∈ C ∧ x ∉ shadow N T ∧ x ∉ F ∧
    x ∉ (threats N T ∩ (C ×ˢ C)).image Prod.fst := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  exact ⟨a,fun c => b (mem_union_left _ (mem_union_left _ c)),
    fun c => b (mem_union_left _ (mem_union_right _ c)),fun c => b (mem_union_right _ c)⟩

lemma repair_disjoint (t : T ⊆ board N) : Disjoint T (repair N T F C) := by
  apply Finset.disjoint_left.mpr
  exact fun _ hx a => (repair_mem a).2.1 (mem_filter.mpr ⟨t hx,Or.inl hx⟩)

lemma union_cap (t : Cap T) (a : Cap A)
    (one : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ A, y ≠ x → det x y z ≠ 0)
    (two : ∀ x ∈ T, ∀ y ∈ A, ∀ z ∈ A, z ≠ y → det x y z ≠ 0) :
    Cap (T ∪ A) := by
  have rot (u v w : Site) : det u v w = det w u v := by unfold det; ring
  intro x hx y hy z hz n m l
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with g|g <;>
    rcases mem_union.mp hz with f|f
  · exact t x h y g z f n m l
  · exact one x h y g z f n
  · rw [rot]
    exact one z f x h y g m.symm
  · exact two x h y g z f l
  · rw [← rot y z x]
    exact one y g z f x h l
  · rw [← rot y z x]
    exact two y g z f x h m.symm
  · rw [rot]
    exact two z f x h y g n
  · exact a x h y g z f n m l

theorem repair_cap (t : T ⊆ board N) (tc : Cap T) (b : C ⊆ board N) (c : Cap C) :
    Cap (T ∪ repair N T F C) := by
  refine union_cap tc (c.sub (fun _ h => (repair_mem h).1)) ?_ ?_
  · intro x hx y hy z hz a d
    exact (repair_mem hz).2.1 (mem_filter.mpr
      ⟨b (repair_mem hz).1, Or.inr ⟨x,hx,y,hy,a,d⟩⟩)
  · intro x hx y hy z hz a d
    have u := (repair_mem hy).1
    have v := (repair_mem hz).1
    have n : y ≠ x := fun e => (Finset.disjoint_left.mp
      (repair_disjoint (F:=F) (C:=C) t) (e.symm ▸ hx)) hy
    have w : (y,z) ∈ threats N T := mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
      ⟨mem_product.mpr ⟨b u,b v⟩,n,a,d⟩⟩
    exact (repair_mem hy).2.2.2 (mem_image.mpr
      ⟨(y,z),mem_inter.mpr ⟨w,mem_product.mpr ⟨u,v⟩⟩,rfl⟩)

theorem repair_size (t : T ⊆ board N) :
    T.card + C.card ≤ (T ∪ repair N T F C).card +
      ((shadow N T ∪ F) ∩ C).card + (threats N T ∩ (C ×ˢ C)).card := by
  let A := shadow N T ∪ F
  let B := threats N T ∩ (C ×ˢ C)
  have s : C ⊆ (repair N T F C ∪ (A ∩ C)) ∪ B.image Prod.fst := by
    intro x hx
    by_cases a : x ∈ A
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨a,hx⟩))
    by_cases e : x ∈ B.image Prod.fst
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
      ⟨hx,fun h => (mem_union.mp h).elim a e⟩))
  have m := (card_le_card s).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_image_le))
  rw [card_union_of_disjoint (repair_disjoint t)]
  change T.card + C.card ≤ T.card + (repair N T F C).card + (A ∩ C).card + B.card
  omega

end Planting
