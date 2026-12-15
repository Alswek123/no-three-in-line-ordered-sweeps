import LargeFit

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}
variable {a : ℕ} {i j : ι} {w : K × K} {x : K}

namespace Pair
variable (Q : Pair P B a)

def atPoint (w : K × K) := Q.good ∩ P.through w

def hits (D : K × K → Prop) := Q.good.filter (fun i => ∃ w, i ∈ P.through w ∧ D w)

theorem hit_cover (D : K × K → Prop) :
    ∃ s : Finset (K × K), (∀ w ∈ s, D w) ∧ (Q.hits D).card ≤ ∑ w ∈ s,(Q.atPoint w).card := by
  have h : ∀ i ∈ Q.hits D, ∃ w, i ∈ P.through w ∧ D w :=
    fun _ hi => (mem_filter.mp hi).2
  choose! f hf using h
  let s := (Q.hits D).image f
  have hs : ∀ w ∈ s,D w := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (hf i hi).2
  refine ⟨s,hs,le_trans ?_ card_biUnion_le⟩
  apply card_le_card
  intro i hi
  exact mem_biUnion.mpr ⟨f i,mem_image_of_mem _ hi,
    mem_inter.mpr ⟨(mem_filter.mp hi).1,(hf i hi).1⟩⟩

theorem atMost (w : K × K) : (Q.atPoint w).card ≤ P.wt w :=
  card_le_card (inter_subset_right ..)

def orderAt (w : K × K) :=
  min (Q.atPoint w).card (2*(P.wt w-2))

theorem orderU (w : K × K) : Thick w (Q.orderAt w) Q.u := by
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq (s:=Q.atPoint w)
    (show Q.orderAt w ≤ (Q.atPoint w).card from min_le_left ..)
  rw [← he]
  intro b hb
  refine P.propagate s (fun i hi => P.through_iff.mp (mem_inter.mp (hs hi)).2) ?_ hb
  intro i hi
  obtain ⟨h1,h2⟩ := mem_inter.mp (hs hi)
  exact (pow_dvd_pow _ (he.le.trans (min_le_right ..))).trans (Q.poleU h1 h2)

theorem hit_common [Infinite K] {r : Bi K} (hr : r ≠ 0) (hc : IsRelPrime r Q.u) :
    (Q.hits (fun z => value z r = 0 ∧ value z Q.u = 0)).card ≤ 2 * td r * td Q.u := by
  obtain ⟨s,hs,h⟩ := Q.hit_cover (fun z => value z r = 0 ∧ value z Q.u = 0)
  let m z := max 1 (Q.orderAt z)
  have hu : ∀ z ∈ s,Thick z (m z) Q.u := by
    intro z hz
    rcases le_total 1 (Q.orderAt z) with e|e
    · rw [show m z = Q.orderAt z from max_eq_right e]
      exact Q.orderU z
    rw [show m z = 1 from max_eq_left e]
    exact thick_one.mpr (hs z hz).2
  have e := bezout s (fun _ => 1) m hr Q.un hc (fun z hz => thick_one.mpr (hs z hz).1) hu
  simp only [one_mul] at e
  rw [mul_assoc]
  refine h.trans (le_trans ?_ (Nat.mul_le_mul_left 2 e))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  have := Q.atMost z
  unfold m orderAt
  omega

end Pair

end Larger

end OddSecants
