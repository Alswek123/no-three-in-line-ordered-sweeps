import TorBasic
/-! Counting fibers without assuming that a projection is injective. -/
namespace TorusSix
open Finset

def slice (S : Board) (f : Pt → ℤ) (k i : ℤ) : Board :=
  S.filter (fun p => f p % k = i)

variable {S T : Board} {f : Pt → ℤ} {p : Pt} {k i : ℤ}

@[simp] lemma mem_slice :
    p ∈ slice S f k i ↔ p ∈ S ∧ f p % k = i := Finset.mem_filter

lemma slice_sub (S : Board) (f : Pt → ℤ) (k i : ℤ) : slice S f k i ⊆ S :=
  Finset.filter_subset _ _

lemma slices_two (S : Board) (f : Pt → ℤ) :
    S.card = (slice S f 2 0).card + (slice S f 2 1).card := by
  have h : slice S f 2 0 ∪ slice S f 2 1 = S := by
    ext p
    by_cases hp : p ∈ S
    · simp only [mem_union,mem_slice,hp,true_and,iff_true]
      omega
    · simp [hp]
  have hd : Disjoint (slice S f 2 0) (slice S f 2 1) := by
    rw [disjoint_left]
    simp only [mem_slice]
    intros
    omega
  exact (congrArg Finset.card h.symm).trans (card_union_of_disjoint hd)

lemma slices_three (S : Board) (f : Pt → ℤ) :
    S.card = (slice S f 3 0).card + (slice S f 3 1).card + (slice S f 3 2).card := by
  have h : slice S f 3 0 ∪ slice S f 3 1 ∪ slice S f 3 2 = S := by
    ext p
    by_cases hp : p ∈ S
    · simp only [mem_union,mem_slice,hp,true_and,iff_true]
      omega
    · simp [hp]
  have hd : Disjoint (slice S f 3 0) (slice S f 3 1) := by
    rw [disjoint_left]
    simp only [mem_slice]
    intros
    omega
  have he : Disjoint (slice S f 3 0 ∪ slice S f 3 1) (slice S f 3 2) := by
    rw [disjoint_left]
    simp only [mem_union,mem_slice]
    intros
    omega
  rw [← card_union_of_disjoint hd,← card_union_of_disjoint he,h]

lemma sum_two {v : ℕ} (h : ∀ i, (slice S f 2 i).card ≤ v) : S.card ≤ 2*v := by
  have := h 0
  have := h 1
  rw [slices_two S f]
  omega

lemma sum_three {v : ℕ} (h : ∀ i, (slice S f 3 i).card ≤ v) : S.card ≤ 3*v := by
  have := h 0
  have := h 1
  have := h 2
  rw [slices_three S f]
  omega

/-- If no two given labels are different in all four parallel classes,
each point has at most four neighbors. -/
lemma point_bound (hp : p ∈ S) (a b c d : Pt → ℤ)
    (hcover : ∀ q ∈ S, a q % 3 = a p % 3 ∨ b q % 3 = b p % 3 ∨
      c q % 3 = c p % 3 ∨ d q % 3 = d p % 3)
    (h1 : (slice S b 3 (b p % 3)).card ≤ 2)
    (h2 : (slice S c 3 (c p % 3)).card ≤ 2)
    (h3 : (slice S d 3 (d p % 3)).card ≤ 2) :
    S.card ≤ (slice S a 3 (a p % 3)).card + 3 := by
  let F (g : Pt → ℤ) := slice S g 3 (g p % 3)
  have h : S ⊆ F a ∪ (F b).erase p ∪ (F c).erase p ∪ (F d).erase p := by
    intro q hq
    by_cases h : q = p
    · subst q
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_slice.mpr ⟨hp,rfl⟩)))
    simp only [F,mem_union,mem_erase,mem_slice,h,hq,true_and]
    rcases hcover q hq with u|u|u|u
    · exact Or.inl (Or.inl (Or.inl u))
    · exact Or.inl (Or.inl (Or.inr ⟨h,u⟩))
    · exact Or.inl (Or.inr ⟨h,u⟩)
    · exact Or.inr ⟨h,u⟩
  have he : ∀ g : Pt → ℤ, ((F g).erase p).card = (F g).card - 1 := by
    intro g
    exact card_erase_of_mem (mem_slice.mpr ⟨hp,rfl⟩)
  have hh := card_le_card h
  have ha := card_union_le (F a) ((F b).erase p)
  have hb := card_union_le (F a ∪ (F b).erase p) ((F c).erase p)
  have hc := card_union_le (F a ∪ (F b).erase p ∪ (F c).erase p) ((F d).erase p)
  rw [he] at ha hb hc
  change (F b).card ≤ 2 at h1
  change (F c).card ≤ 2 at h2
  change (F d).card ≤ 2 at h3
  change S.card ≤ (F a).card + 3
  omega

end TorusSix
