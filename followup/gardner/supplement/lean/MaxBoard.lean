import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MCap
open Finset
open scoped Classical
noncomputable section

abbrev Pt := ℤ × ℤ

def board (n : ℕ) : Finset Pt := Ico 0 (n:ℤ) ×ˢ Ico 0 (n:ℤ)

lemma mem_board {z : Pt} {n : ℕ} : z ∈ board n ↔
    (0 ≤ z.1 ∧ z.1 < n) ∧ 0 ≤ z.2 ∧ z.2 < n := by simp [board]

lemma board_card (n : ℕ) : (board n).card = n^2 := by simp [board,Int.card_Ico,sq]

def cross (u v : Pt) : ℤ := u.1*v.2-u.2*v.1

def det (a b c : Pt) : ℤ := cross (b-a) (c-a)

def Cap (S : Finset Pt) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0

def Covered (S : Finset Pt) (z : Pt) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ det a b z = 0

def Maximal (n : ℕ) (S : Finset Pt) : Prop :=
  S ⊆ board n ∧ Cap S ∧ ∀ z ∈ board n, z ∉ S → ¬Cap (insert z S)

variable {n : ℕ} {S T : Finset Pt}

lemma Cap.mono (ht : Cap T) (h : S ⊆ T) : Cap S :=
  fun a ha b hb c hc => ht a (h ha) b (h hb) c (h hc)

theorem extend (hs : S ⊆ board n) (hc : Cap S) : ∃ T, S ⊆ T ∧ Maximal n T := by
  let C := (board n).powerset.filter fun t => S ⊆ t ∧ Cap t
  have start : S ∈ C := mem_filter.mpr ⟨mem_powerset.mpr hs,Subset.rfl,hc⟩
  obtain ⟨T,ht,best⟩ := exists_max_image C card ⟨_,start⟩
  obtain ⟨ht,st,ct⟩ := mem_filter.mp ht
  have tb := mem_powerset.mp ht
  refine ⟨T,st,tb,ct,?_⟩
  intro z hz out hnew
  have member : insert z T ∈ C := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hz tb),Subset.trans st (subset_insert _ _),hnew⟩
  have e := best _ member
  rw [card_insert_of_not_mem out] at e
  omega

lemma exists_size (n : ℕ) : ∃ k : ℕ, ∃ T, Maximal n T ∧ T.card = k := by
  obtain ⟨T,_,h⟩ := extend (n := n) (S := ∅) (empty_subset _) (by simp [Cap])
  exact ⟨T.card,T,h,rfl⟩

/-- Minimum cardinality over inclusion-maximal caps on the board. -/
def minimum (n : ℕ) := Nat.find (exists_size n)

theorem minimum_spec (n : ℕ) : ∃ T, Maximal n T ∧ T.card = minimum n :=
  Nat.find_spec (exists_size n)

theorem minimum_le (h : Maximal n T) : minimum n ≤ T.card :=
  Nat.find_min' (exists_size n) ⟨T,h,rfl⟩

theorem column_two (h : Cap T) (x : ℤ) :
    (T.filter fun a => a.1 = x).card ≤ 2 := by
  by_contra! e
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp e
  obtain ⟨ha,ax⟩ := mem_filter.mp ha
  obtain ⟨hb,bx⟩ := mem_filter.mp hb
  obtain ⟨hc,cx⟩ := mem_filter.mp hc
  exact h a ha b hb c hc ab ac bc (by simp [det,cross,ax,bx,cx])

theorem cap_size_columns (h : Cap T) (X : Finset ℤ) (hX : ∀ a ∈ T, a.1 ∈ X) :
    T.card ≤ 2 * X.card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) hX]
  exact (sum_le_sum (fun x _ => column_two h x)).trans (by simp [mul_comm])

/-- The cost of completing a partial cover is bounded by twice the number
of exceptional columns. -/
theorem finish (hs : S ⊆ board n) (hc : Cap S) (X : Finset ℤ)
    (hcover : ∀ z ∈ board n, z.1 ∉ X → Covered S z) :
    ∃ T, Maximal n T ∧ T.card ≤ S.card + 2*X.card := by
  obtain ⟨T,st,ht⟩ := extend hs hc
  have left : ∀ a ∈ T \ S, a.1 ∈ X := by
    intro z hz
    obtain ⟨hz,out⟩ := mem_sdiff.mp hz
    by_contra h
    obtain ⟨a,ha,b,hb,ne,e⟩ := hcover z (ht.1 hz) h
    exact ht.2.1 a (st ha) b (st hb) z hz ne
      (by rintro rfl; exact out ha) (by rintro rfl; exact out hb) e
  have small := cap_size_columns (ht.2.1.mono sdiff_subset) X left
  have size := card_sdiff_add_card_eq_card st
  exact ⟨T,ht,by omega⟩

end
end MCap
