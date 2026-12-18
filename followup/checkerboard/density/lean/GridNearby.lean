import GridPairs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

namespace GridDensity
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000


def block (a : ℕ) (e : ℤ) : Finset Site :=
  ((range a) ×ˢ (range a)).image fun p => (2*(p.1:ℤ)+e,2*(p.2:ℤ)+e)

def shifts (a : ℕ) := block a 0 ∪ block a 1

lemma block_count (a : ℕ) (e : ℤ) : (block a e).card = a^2 := by
  unfold block
  rw [card_image_of_injective,card_product,card_range,pow_two]
  intro x y eq
  simp only [Prod.mk.injEq] at eq
  exact Prod.ext (by omega) (by omega)

lemma shifts_count (a : ℕ) : (shifts a).card = 2*a^2 := by
  have d : Disjoint (block a 0) (block a 1) := by
    rw [Finset.disjoint_left]
    intro x h k
    obtain ⟨u,_,hu⟩ := mem_image.mp h
    obtain ⟨v,_,hv⟩ := mem_image.mp k
    have e := congrArg Prod.fst (hu.trans hv.symm)
    dsimp at e
    omega
  rw [shifts,card_union_of_disjoint d,block_count,block_count,two_mul]

lemma member (a : ℕ) {e : ℤ} (he : e=0 ∨ e=1) {x : Site} (hx : x ∈ block a e) :
    0 ≤ x.1 ∧ x.1 ≤ 2*(a:ℤ) ∧ 0 ≤ x.2 ∧ x.2 ≤ 2*(a:ℤ) ∧ (x.1+x.2)%2=0 := by
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hx
  simp only [mem_product,mem_range] at h
  dsimp
  omega

lemma shift_box (a : ℕ) : Box (shifts a) (2*(a:ℤ)) := by
  intro x h
  rcases mem_union.mp h with h|h
  · have z := member a (Or.inl rfl) h
    exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩
  · have z := member a (Or.inr rfl) h
    exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩

lemma shift_even (a : ℕ) {x : Site} (h : x ∈ shifts a) : (x.1+x.2)%2=0 := by
  rcases mem_union.mp h with h|h
  · exact (member a (Or.inl rfl) h).2.2.2.2
  · exact (member a (Or.inr rfl) h).2.2.2.2

lemma long_enough (n a m : ℕ) (ha : 1000 ≤ a) (hu : 169*n < 25*(a+1)^2)
    (hm : 50*m ≤ 79*n) : 17*m ≤ 2*(shifts a).card := by
  rw [shifts_count]
  have sq := Nat.mul_le_mul_left a ha
  nlinarith

theorem short_vector (n a : ℕ) (s b : Finset Site) (L : Legal s)
    (ha : 1000 ≤ a) (hl : 25*a^2 ≤ 169*n) (hu : 169*n < 25*(a+1)^2)
    (hm : 50*s.card ≤ 79*n) (cov : Covers b s (shifts a))
    (f : Site → ℚ)
    (h : 241186*((shifts a).card:ℚ)^2 ≤
      10000 * ∑ z ∈ b, (2*f z*(hits s (shifts a) z:ℚ) - f z ^ 2)) :
    ∃ d : Site, d ≠ 0 ∧ 25*d.1^2 ≤ 676*(n:ℤ) ∧ 25*d.2^2 ≤ 676*(n:ℤ) ∧
      25 ≤ (starts s d).card ∧ Disjoint (starts s d) (moved (starts s d) d) ∧
      starts s d ∪ moved (starts s d) d ⊆ s ∧
      50 ≤ (starts s d ∪ moved (starts s d) d).card := by
  have ne : 0 < (shifts a).card := by
    rw [shifts_count]
    have : 0 < a := by omega
    positivity
  obtain ⟨d,e,l,r,rest⟩ := twenty_five b s (shifts a) cov L _ (shift_box a) ne
    (long_enough n a _ ha hu hm) f h
  have x : 25*(a:ℤ)^2 ≤ 169*n := by exact_mod_cast hl
  have bounded (u : ℤ) (h : |u| ≤ 2*(a:ℤ)) : 25*u^2 ≤ 676*(n:ℤ) := by
    rcases abs_le.mp h with ⟨h1,h2⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
  exact ⟨d,e,bounded _ l,bounded _ r,rest⟩

end GridDensity
