import WinParity
import Mathlib.Data.Finset.Union

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! The one- or two-edge reduction, adapted from the earlier local-count proof. -/
variable {V : Type*} [DecidableEq V]

def Tri (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = 3

def Thin (E : Finset (Finset V)) : Prop :=
  ∀ F ⊆ E, F.Nonempty → 9 * F.card < 5 * (F.biUnion id).card

def front (E : Finset (Finset V)) (U : Finset V) :=
  E.filter fun e => 2 ≤ (e ∩ U).card

def charge (U : Finset V) (x : V) (e : Finset V) : ℕ :=
  if x ∈ e then (e ∩ U).card else 0

def near (E : Finset (Finset V)) (U : Finset V) (x : V) : Finset V :=
  (front E U).biUnion fun e => if x ∈ e then (e ∩ U).erase x else ∅

theorem one_edge {U e : Finset V} (h : e.card = 3) (h2 : 2 ≤ (e ∩ U).card) :
    (∑ x ∈ U, charge U x e) + 5 * (e \ U).card = 9 := by
  have hf : U.filter (fun x => x ∈ e) = e ∩ U := by
    ext x
    simp [and_comm]
  have hh := card_sdiff_add_card_inter e U
  have hv : (∑ x ∈ U, charge U x e) = (e ∩ U).card * (e ∩ U).card := by
    unfold charge
    rw [← sum_filter, hf, sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [hv]
  have hd : (e ∩ U).card = 2 ∨ (e ∩ U).card = 3 := by omega
  rcases hd with z|z <;> rw [z] <;> omega

theorem total {E : Finset (Finset V)} (h : Tri E) (U : Finset V) :
    (∑ x ∈ U, ∑ e ∈ front E U, charge U x e) +
      5 * ∑ e ∈ front E U, (e \ U).card = 9 * (front E U).card := by
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  have hi := sum_eq_card_nsmul (s := front E U)
    (f := fun e => (∑ x ∈ U, charge U x e) + 5 * (e \ U).card)
    (b := 9) (fun e he => one_edge (h e (mem_filter.mp he).1) (mem_filter.mp he).2)
  rw [hi, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

theorem cover (F : Finset (Finset V)) (U : Finset V) :
    (F.biUnion id).card ≤ U.card + ∑ e ∈ F, (e \ U).card := by
  have hs : F.biUnion id ⊆ U ∪ F.biUnion (fun e => e \ U) := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    by_cases h : x ∈ U
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_sdiff.mpr ⟨hx,h⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

theorem cheap {E : Finset (Finset V)} (h : Tri E) (g : Thin E)
    {U : Finset V} (u : U.Nonempty) :
    ∃ x ∈ U, (∑ e ∈ front E U, charge U x e) < 5 := by
  by_contra hn
  have le : ∀ x ∈ U, 5 ≤ ∑ e ∈ front E U, charge U x e := by
    intro x hx
    exact Nat.le_of_not_gt (fun a => hn ⟨x,hx,a⟩)
  have l := sum_le_sum le
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at l
  have t := total h U
  by_cases hem : (front E U).Nonempty
  · have s := g (front E U) (filter_subset _ _) hem
    have r := cover (front E U) U
    omega
  · have z := not_nonempty_iff_eq_empty.mp hem
    obtain ⟨x,hx⟩ := u
    have ll := le x hx
    simp [z] at ll

def star (E : Finset (Finset V)) (x : V) : Finset (Finset V) := E.filter (x ∈ ·)

def core (E : Finset (Finset V)) : Finset V :=
  (E.biUnion id).filter fun x => 2 ≤ (star E x).card

theorem private_star {E : Finset (Finset V)} {x : V} {e : Finset V}
    (he : e ∈ E) (hx : x ∈ e) (hn : x ∉ core E) : star E x = {e} := by
  have h₁ : e ∈ star E x := mem_filter.mpr ⟨he,hx⟩
  have h₂ : (star E x).card < 2 := Nat.lt_of_not_ge (fun h =>
    hn (mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,he,hx⟩,h⟩))
  have h₃ : (star E x).Nonempty := ⟨e,h₁⟩
  obtain ⟨f,hf⟩ := card_eq_one.mp (show (star E x).card = 1 by
    have := card_pos.mpr h₃
    omega)
  rw [hf] at h₁
  rw [mem_singleton.mp h₁,hf]

theorem reduce_family {E : Finset (Finset V)} (h : Tri E) (g : Thin E)
    (ne : E.Nonempty) :
    (∃ e ∈ E, 2 ≤ (e \ core E).card) ∨
    (∃ x ∈ core E, (star E x).card = 2 ∧
      ∀ e ∈ star E x, (e \ core E).card = 1) := by
  by_cases small : ∃ e ∈ E, 2 ≤ (e \ core E).card
  · exact Or.inl small
  right
  have cnt (e : Finset V) (he : e ∈ E) : 2 ≤ (e ∩ core E).card := by
    have hh := card_sdiff_add_card_inter e (core E)
    have h₁ := h e he
    have h₂ : ¬ 2 ≤ (e \ core E).card := fun h₃ => small ⟨e,he,h₃⟩
    omega
  have hcore : (core E).Nonempty := by
    obtain ⟨e,he⟩ := ne
    have hl := cnt e he
    have hu := card_le_card (inter_subset_right (s₁ := e) (s₂ := core E))
    exact card_pos.mp (by omega)
  have ff : front E (core E) = E := filter_true_of_mem cnt
  obtain ⟨x,hx,hs⟩ := cheap h g hcore
  rw [ff] at hs
  have ha : 2 ≤ (star E x).card := (mem_filter.mp hx).2
  have hsum : (∑ e ∈ star E x, (e ∩ core E).card) < 5 := by
    unfold star
    rw [sum_filter]
    exact hs
  have hle (e : Finset V) (he : e ∈ star E x) := cnt e (mem_filter.mp he).1
  have lo : (∑ _ ∈ star E x, 2) ≤ ∑ e ∈ star E x, (e ∩ core E).card :=
    sum_le_sum hle
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at lo
  have two : (star E x).card = 2 := by omega
  refine ⟨x,hx,two,?_⟩
  intro e he
  have hl := hle e he
  have ht := h e (mem_filter.mp he).1
  have hh := card_sdiff_add_card_inter e (core E)
  have r : (∑ _ ∈ (star E x).erase e, 2) ≤
      ∑ f ∈ (star E x).erase e, (f ∩ core E).card :=
    sum_le_sum (fun f hf => hle f (mem_of_mem_erase hf))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem he] at r
  rw [← add_sum_erase _ (fun f => (f ∩ core E).card) he] at hsum
  omega

end Bundles
end Reveal
