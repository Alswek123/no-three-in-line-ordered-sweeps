import FareySmall

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Combining both deletions with a single loss bound. -/

def keep (n L T U Y : ℕ) (S : Board) :=
  trim n L T U S \ deletions (small n L Y) S

theorem keep_sub (n L T U Y : ℕ) (S : Board) : keep n L T U Y S ⊆ S :=
  (show keep n L T U Y S ⊆ trim n L T U S from sdiff_subset).trans (trim_sub _ _ _ _ _)

theorem keep_valid {n L T U Y : ℕ} (hn : n < 2^L) (hT : T < 2^L) (hU : U < 2^L)
    (tu : T ≤ U) {S : Board} (hg : S ⊆ grid n) (hf : FourFree S) :
    FourFree (keep n L T U Y S) ∧ Far n T U (keep n L T U Y S) ∧
    Wide n Y (keep n L T U Y S) := by
  have a : keep n L T U Y S ⊆ trim n L T U S := sdiff_subset
  have b : keep n L T U Y S ⊆ widen n L Y S := by
    intro v hv
    exact mem_sdiff.mpr ⟨keep_sub _ _ _ _ _ _ hv,(mem_sdiff.mp hv).2⟩
  obtain ⟨x,y⟩ := trim_works hn hT hU hg
  have f := combined tu (hf.subset (trim_sub _ _ _ _ _)) x y
  exact ⟨hf.subset (keep_sub _ _ _ _ _ _),
    fun p q c e gc ge h j => f p q c e gc ge (h.trans a) (j.trans a),
    fun p c gc h => wide_delete hn hg p c gc (h.trans b)⟩

theorem wide_cost {n L T U Y : ℕ}
    {W : Finset Board} {μ : Board → ℝ} (hp : ∀ S ∈ W, 0 ≤ μ S)
    {C : ℝ} (hC : 0 ≤ C) (hn : 0 < n)
    (h3 : Budget W μ 3 (C/(n:ℝ)^3)) :
    ∑ S ∈ W, μ S * (trim n L T U S).card ≤
      (∑ S ∈ W, μ S * (keep n L T U Y S).card) + 256*C*Y*L^2 := by
  have a := hit_mean (F := small n L Y) h3 (fun _ h => small_size h)
  have b : ((small n L Y).card : ℝ) ≤ 256*Y*(L:ℝ)^2*n^3 := by
    exact_mod_cast small_bound n L Y
  have e : ((small n L Y).card : ℝ)*(C/(n:ℝ)^3) ≤ 256*C*Y*L^2 := by
    refine (mul_le_mul_of_nonneg_right b (show 0 ≤ C/(n:ℝ)^3 by positivity)).trans ?_
    have nz : (n:ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp
    ring
  refine le_trans ?_ (add_le_add (le_refl _) (a.trans e))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp S hS)
  have q : (trim n L T U S ∩ deletions (small n L Y) S).card ≤ (hits (small n L Y) S).card :=
    (card_le_card inter_subset_right).trans card_image_le
  have u : (trim n L T U S).card ≤
      (keep n L T U Y S).card + (hits (small n L Y) S).card :=
    (card_sdiff_add_card_inter _ _).symm.le.trans (Nat.add_le_add_left q _)
  exact_mod_cast u

theorem keep_cost {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    {W : Finset Board} {μ : Board → ℝ} (hp : ∀ S ∈ W, 0 ≤ μ S)
    {C : ℝ} (hC : 0 ≤ C)
    (h3 : Budget W μ 3 (C/(n:ℝ)^3))
    (h6 : Budget W μ 6 (C/(n:ℝ)^6)) (h5 : Budget W μ 5 (C/(n:ℝ)^5)) :
    ∑ S ∈ W, μ S * S.card ≤
      (∑ S ∈ W, μ S * (keep n L (n/L^6) (n^2/L^6) (n/L^3) S).card) + 512256*C*n/L := by
  have a := expected_cost (L := L) (T := n/L^6) (U := n^2/L^6) hn hp hC h6 h5
  have b := wide_cost (L := L) (T := n/L^6) (U := n^2/L^6) (Y := n/L^3) hp hC hn h3
  have c := price_log hn hL hC
  have f : (↑(n/L^3):ℝ)*L^3 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (L^3)
  have g : 256*C*↑(n/L^3)*(L:ℝ)^2 ≤ 256*C*n/L := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left f (show 0 ≤ 256*C by positivity))
  rw [show (512256:ℝ)*C*n/L = 512000*C*n/L + 256*C*n/L by ring]
  linarith only [a,b,c,g]

end Separation
