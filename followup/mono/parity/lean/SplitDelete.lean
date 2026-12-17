import SplitPairs

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! Hit all forbidden unions. A source and target meeting in two
vertices are excluded by the no-four hypothesis. -/

def contained (A : Catalog) (S : Board) := A.filter (fun T => T ⊆ S)

def pick (T : Board) : Site := if h : T.Nonempty then h.choose else 0

def cut (A : Catalog) (S : Board) := (contained A S).image pick

theorem cut_card (A : Catalog) (S : Board) : (cut A S).card ≤ (contained A S).card :=
  card_image_le

theorem hit_cut {A : Catalog} {S T : Board}
    (ha : T ∈ A) (hs : T ⊆ S) (hp : 0 < T.card) : pick T ∈ cut A S ∧ pick T ∈ T := by
  have h := card_pos.mp hp
  exact ⟨mem_image.mpr ⟨T,mem_filter.mpr ⟨ha,hs⟩,rfl⟩,
    by rw [pick,dif_pos h]; exact h.choose_spec⟩

def remove (X Y Z : Catalog) (S : Board) := S \ (cut X S ∪ cut Y S ∪ cut Z S)

theorem remove_sub (X Y Z : Catalog) (S : Board) : remove X Y Z S ⊆ S := sdiff_subset

theorem remove_cost (X Y Z : Catalog) (S : Board) :
    S.card ≤ (remove X Y Z S).card+
    ((contained X S).card + (contained Y S).card + (contained Z S).card) := by
  let D := cut X S ∪ cut Y S ∪ cut Z S
  have h : (S ∩ D).card ≤ D.card := card_le_card inter_subset_right
  have q : D.card ≤ ((contained X S).card + (contained Y S).card +
      (contained Z S).card) :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (cut_card X S) (cut_card Y S))) (cut_card Z S))
  exact (card_sdiff_add_card_inter S D).symm.le.trans (Nat.add_le_add_left (h.trans q) _)

theorem remove_avoids {X Y Z : Catalog} {S T : Board}
    (hs : T ⊆ remove X Y Z S) (hp : 0 < T.card) :
    T ∉ X ∧ T ∉ Y ∧ T ∉ Z := by
  have h := hs.trans (remove_sub _ _ _ _)
  constructor
  · intro hx
    obtain ⟨a,b⟩ := hit_cut hx h hp
    exact (mem_sdiff.mp (hs b)).2 (mem_union_left _ (mem_union_left _ a))
  constructor
  · intro hy
    obtain ⟨a,b⟩ := hit_cut hy h hp
    exact (mem_sdiff.mp (hs b)).2 (mem_union_left _ (mem_union_right _ a))
  · intro hz
    obtain ⟨a,b⟩ := hit_cut hz h hp
    exact (mem_sdiff.mp (hs b)).2 (mem_union_right _ a)

variable {n B L : ℕ} (E : Encoding n B L)
variable (F : Menu) (G H : Board → Menu)

def retain (S : Board) := remove (zone E E.grid F) (joins E 5 id G)
    (joins E 6 (fun _ => E.grid) H) S

def LinearOn (S : Board) := ∀ T ∈ E.triples, ∀ U ∈ E.triples, T ⊆ S → U ⊆ S →
    T ≠ U → (T ∩ U).card ≤ 1

def Avoid (S : Board) := ∀ T ∈ E.triples, T ⊆ S →
  T ∉ zone E E.grid F ∧ (∀ U ∈ E.triples, U ⊆ S → T ≠ U →
    ((T ∩ U).card = 1 → T ∉ zone E U (G U)) ∧
    ((T ∩ U).card = 0 → T ∉ zone E E.grid (H U)))

theorem retained_sub (S : Board) : retain E F G H S ⊆ S := remove_sub _ _ _ _

theorem retained_good (S : Board) : Avoid E F G H (retain E F G H S) := by
  intro T ht ts
  have a := (E.shape T ht).2
  have p : 0 < T.card := by omega
  refine ⟨(remove_avoids ts p).1,?_⟩
  intro U hu us _
  have b := (E.shape U hu).2
  have u := card_union_add_card_inter T U
  have z : T ∪ U ⊆ retain E F G H S := union_subset ts us
  constructor
  · intro e bad
    have j : (T ∪ U).card = 5 := by omega
    exact (remove_avoids z (by omega)).2.1 (joins_mem E (A:=id) (F:=G) hu bad j)
  · intro e bad
    have j : (T ∪ U).card = 6 := by omega
    exact (remove_avoids z (by omega)).2.2
      (joins_mem E (A:=fun _ => E.grid) (F:=H) hu bad j)

theorem dichotomy {S T U : Board} (h : LinearOn E S) (ht : T ∈ E.triples)
    (hu : U ∈ E.triples) (ts : T ⊆ retain E F G H S) (us : U ⊆ retain E F G H S)
    (ne : T ≠ U) :
    ((T ∩ U).card = 0 ∧ T ∉ zone E E.grid (H U)) ∨
    ((T ∩ U).card = 1 ∧ T ∉ zone E U (G U)) := by
  have t := h T ht U hu (ts.trans (retained_sub _ _ _ _ _))
    (us.trans (retained_sub _ _ _ _ _)) ne
  have a := (retained_good E F G H S T ht ts).2 U hu us ne
  rcases Nat.eq_zero_or_pos (T ∩ U).card with e|e
  · exact Or.inl ⟨e,a.2 e⟩
  · exact Or.inr ⟨by omega,a.1 (by omega)⟩

end Layers
end Reveal
