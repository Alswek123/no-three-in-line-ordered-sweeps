import SplitMean
import SplitScores
import SplitRound

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! Finite loss, with distinct costs for one's own word, a common
anchor, and an arbitrary source triple elsewhere on the board. -/

variable {n B L : ℕ} (E : Encoding n B L)
variable {K C : ℝ} {W : Catalog} {μ : Board → ℝ}
variable {F : Menu} {G H : Board → Menu}

def near (L : ℕ) : ℝ := 8/(L:ℝ)^2
def joint (L : ℕ) : ℝ := 8/(L:ℝ)^3
def far (n L : ℕ) : ℝ := 8/((n:ℝ)*L^3)
def loss (n L : ℕ) (C : ℝ) : ℝ := 2655936*C*n/L

theorem price_bound (bp : 0 < B) (hn : 0 < n) (hl : 0 < L)
    (hc : 0 ≤ C) (hc₀ : K*n*L^3 ≤ (B:ℝ)^2) :
    expense n B L C K (near L) (joint L) (far n L) ≤ loss n L C := by
  have n₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have l₁ : (1:ℝ) ≤ L := by exact_mod_cast hl
  have p : K/(B:ℝ)^2 ≤ 1/((n:ℝ)*L^3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have q : K/(B:ℝ)^2 ≤ 1/(L:ℝ)^3 := p.trans
    (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) n₁))
  have r : K/(B:ℝ)^2 ≤ 1/(L:ℝ)^2 := q.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ l₁ (by decide)))
  unfold expense
  have x := mul_le_mul_of_nonneg_left (add_le_add r (le_refl (near L)))
    (by positivity : 0 ≤ 192*C*n*L)
  have y := mul_le_mul_of_nonneg_left (add_le_add q (le_refl (joint L)))
    (by positivity : 0 ≤ 221184*C*n*L^2)
  have z := mul_le_mul_of_nonneg_left (add_le_add p (le_refl (far n L)))
    (by positivity : 0 ≤ 73728*C*n^2*L^2)
  refine (add_le_add (add_le_add x y) z).trans ?_
  unfold loss near joint far
  apply le_of_eq
  field_simp
  ring

theorem exists_great {ι : Type} {a : Finset ι} {w : ι → ℝ}
    (mass : ∑ i ∈ a, w i = 1) (pos : ∀ i ∈ a, 0 ≤ w i)
    (f : ι → ℝ) (t : ℝ) (le : t ≤ ∑ i ∈ a, w i*f i) :
    ∃ i ∈ a, t ≤ f i := by
  have h : a.Nonempty := by
    by_contra! e
    rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at mass
    norm_num at mass
  obtain ⟨i,hi,hm⟩ := exists_max_image a f h
  refine ⟨i,hi,le.trans ?_⟩
  have q := sum_le_sum (s:=a) (fun j hj => mul_le_mul_of_nonneg_left (hm j hj) (pos j hj))
  rw [← sum_mul,mass,one_mul] at q
  exact q

theorem finite_avoidance (bp : 0 < B) (hn : 0 < n) (hl : 0 < L)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hc₀ : K*n*L^3 ≤ (B:ℝ)^2)
    (hf : Light K (near L) F)
    (hg : ∀ U ∈ E.triples, Light K (joint L) (G U))
    (hh : ∀ U ∈ E.triples, Light K (far n L) (H U))
    (mass : ∑ S ∈ W, μ S = 1) (pos : ∀ S ∈ W, 0 ≤ μ S)
    (h₃ : Budget W μ 3 (C/(n:ℝ)^3))
    (h₅ : Budget W μ 5 (C/(n:ℝ)^5))
    (h₆ : Budget W μ 6 (C/(n:ℝ)^6)) :
    ∃ S ∈ W, ∃ V ⊆ S, Avoid E F G H V ∧
      (∑ U ∈ W, μ U*U.card) - loss n L C ≤ V.card := by
  have h := mean_bound E bp hn hk hc (by unfold near; positivity)
    (by unfold joint; positivity) (by unfold far; positivity) hf hg hh pos h₃ h₅ h₆
  have g := price_bound bp hn hl hc hc₀
  have e := sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl g))
  obtain ⟨S,hs,c⟩ := exists_great mass pos (fun S => ((retain E F G H S).card:ℝ)) _ e
  exact ⟨S,hs,_,retained_sub E F G H S,retained_good E F G H S,c⟩

end Layers
end Reveal
