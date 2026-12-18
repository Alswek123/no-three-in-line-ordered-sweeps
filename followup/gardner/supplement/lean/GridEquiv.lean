import MaxBoard
import GridCover

/-!
The two constructions of the minimum use different coordinate types and
different definitions of maximality. This file identifies their admissible
families, including on the empty board.
-/
namespace GardnerBounds

open Finset

def coords : MCap.Pt ≃ Fifths.Site where
  toFun x i := if i = 0 then x.1 else x.2
  invFun s := (s 0, s 1)
  left_inv x := by simp
  right_inv s := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp

def toSites (S : Finset MCap.Pt) : Finset Fifths.Site :=
  S.map coords.toEmbedding

def toPairs (T : Finset Fifths.Site) : Finset MCap.Pt :=
  T.map coords.symm.toEmbedding

@[simp] theorem mem_sites {x : MCap.Pt} {S : Finset MCap.Pt} :
    coords x ∈ toSites S ↔ x ∈ S := by
  simp [toSites, Finset.mem_map]

@[simp] theorem mem_pairs {x : MCap.Pt} {T : Finset Fifths.Site} :
    x ∈ toPairs T ↔ coords x ∈ T := by
  rw [toPairs, mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hz
  · intro hx
    exact ⟨coords x, hx, coords.symm_apply_apply x⟩

theorem sites_pairs (T : Finset Fifths.Site) : toSites (toPairs T) = T := by
  ext z
  obtain ⟨x, rfl⟩ := coords.surjective z
  rw [mem_sites, mem_pairs]

theorem card_sites (S : Finset MCap.Pt) : (toSites S).card = S.card :=
  card_map coords.toEmbedding

theorem card_pairs (T : Finset Fifths.Site) : (toPairs T).card = T.card :=
  card_map coords.symm.toEmbedding

theorem board_iff {N : ℕ} {x : MCap.Pt} :
    coords x ∈ Fifths.board N ↔ x ∈ MCap.board N := by
  rw [Fifths.mem_board, MCap.mem_board]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h₀, h₁⟩ i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact h₀
    · exact h₁

theorem board_subset {N : ℕ} {S : Finset MCap.Pt} :
    toSites S ⊆ Fifths.board N ↔ S ⊆ MCap.board N := by
  constructor
  · intro h x hx
    exact board_iff.mp (h (mem_sites.mpr hx))
  · intro h z hz
    obtain ⟨x, rfl⟩ := coords.surjective z
    exact board_iff.mpr (h (mem_sites.mp hz))

theorem same_det (x y z : MCap.Pt) :
    Fifths.det (coords x) (coords y) (coords z) = MCap.det x y z :=
  rfl

theorem cap_iff {S : Finset MCap.Pt} :
    Fifths.Cap (toSites S) ↔ MCap.Cap S := by
  constructor
  · intro h x hx y hy z hz xy xz yz
    rw [← same_det]
    exact h _ (mem_sites.mpr hx) _ (mem_sites.mpr hy) _ (mem_sites.mpr hz)
      (fun e => xy (coords.injective e.symm)) (fun e => xz (coords.injective e.symm))
      (fun e => yz (coords.injective e.symm))
  · intro h x hx y hy z hz yx zx zy
    obtain ⟨a, rfl⟩ := coords.surjective x
    obtain ⟨b, rfl⟩ := coords.surjective y
    obtain ⟨c, rfl⟩ := coords.surjective z
    rw [same_det]
    exact h _ (mem_sites.mp hx) _ (mem_sites.mp hy) _ (mem_sites.mp hz)
      (fun e => yx (congrArg coords e.symm)) (fun e => zx (congrArg coords e.symm))
      (fun e => zy (congrArg coords e.symm))

theorem maximal_iff {N : ℕ} {S : Finset MCap.Pt} :
    Fifths.MaxCap N (toSites S) ↔ MCap.Maximal N S := by
  constructor
  · rintro ⟨b, c, h⟩
    refine ⟨board_subset.mp b, cap_iff.mp c, ?_⟩
    intro x hx nx cx
    have sub : toSites S ⊆ toSites (insert x S) := by
      intro y hy
      obtain ⟨a, rfl⟩ := coords.surjective y
      exact mem_sites.mpr (mem_insert_of_mem (mem_sites.mp hy))
    have hb := board_subset.mpr (insert_subset hx (board_subset.mp b))
    have hs := h _ hb sub (cap_iff.mpr cx)
    exact nx (mem_sites.mp (hs (mem_sites.mpr (mem_insert_self x S))))
  · rintro ⟨b, c, h⟩
    refine ⟨board_subset.mpr b, cap_iff.mpr c, ?_⟩
    intro T hT sub cap y hy
    obtain ⟨x, rfl⟩ := coords.surjective y
    apply mem_sites.mpr
    by_contra nx
    apply h x (board_iff.mp (hT hy)) nx
    apply cap_iff.mp
    apply cap.sub
    intro z hz
    obtain ⟨a, rfl⟩ := coords.surjective z
    rcases mem_insert.mp (mem_sites.mp hz) with e | ha
    · exact e.symm ▸ hy
    · exact sub (mem_sites.mpr ha)

end GardnerBounds
