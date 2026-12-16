import CyclicBase

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {F : Type*} [Field F]

namespace Vanish
theorem deg0 {S : Finset F} (size : 0 < S.card) {a : F}
    (h : ∀ x ∈ S, (a) = 0) :
    a = 0 := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  exact h z hz

theorem deg1 {S : Finset F} (size : 1 < S.card) {a b : F}
    (h : ∀ x ∈ S, (a)*x + (b) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  have m : 0 < (S.erase z).card := by rw [card_erase_of_mem hz];omega
  have t (x : F) (hx : x ∈ S.erase z) :
      ((a)) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (mem_erase.mp hx).1)
    linear_combination h x (mem_erase.mp hx).2 - h z hz
  obtain h0 := deg0 m t
  have yy := h z hz
  simp_all

theorem deg2 {S : Finset F} (size : 2 < S.card) {a b c : F}
    (h : ∀ x ∈ S, (a)*x^2 + (b)*x + (c) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  have m : 1 < (S.erase z).card := by rw [card_erase_of_mem hz];omega
  have t (x : F) (hx : x ∈ S.erase z) :
      ((a))*x + ((a)*z + (b)) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (mem_erase.mp hx).1)
    linear_combination h x (mem_erase.mp hx).2 - h z hz
  obtain ⟨h0,h1⟩ := deg1 m t
  have yy := h z hz
  simp_all

theorem deg3 {S : Finset F} (size : 3 < S.card) {a b c d : F}
    (h : ∀ x ∈ S, (a)*x^3 + (b)*x^2 + (c)*x + (d) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  have m : 2 < (S.erase z).card := by rw [card_erase_of_mem hz];omega
  have t (x : F) (hx : x ∈ S.erase z) :
      ((a))*x^2 + ((a)*z + (b))*x + ((a)*z^2 + (b)*z + (c)) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (mem_erase.mp hx).1)
    linear_combination h x (mem_erase.mp hx).2 - h z hz
  obtain ⟨h0,h1,h2⟩ := deg2 m t
  have yy := h z hz
  simp_all

theorem deg4 {S : Finset F} (size : 4 < S.card) {a b c d e : F}
    (h : ∀ x ∈ S, (a)*x^4 + (b)*x^3 + (c)*x^2 + (d)*x + (e) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  have m : 3 < (S.erase z).card := by rw [card_erase_of_mem hz];omega
  have t (x : F) (hx : x ∈ S.erase z) :
      ((a))*x^3 + ((a)*z + (b))*x^2 + ((a)*z^2 + (b)*z + (c))*x + ((a)*z^3 + (b)*z^2 + (c)*z + (d)) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (mem_erase.mp hx).1)
    linear_combination h x (mem_erase.mp hx).2 - h z hz
  obtain ⟨h0,h1,h2,h3⟩ := deg3 m t
  have yy := h z hz
  simp_all

end Vanish

end CyclicTriples
