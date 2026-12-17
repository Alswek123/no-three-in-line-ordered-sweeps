import SplitDelete

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! Finite first-moment estimate. The law of the set need not be a product.
The hit count follows the earlier finite argument for direction separation. -/

def Budget (W : Catalog) (μ : Board → ℝ) (k : ℕ) (z : ℝ) : Prop :=
  ∀ b : Board, b.card = k → ∑ S ∈ W.filter (fun S => b ⊆ S), μ S ≤ z

theorem hit_mean {W F : Catalog} {μ : Board → ℝ} {k : ℕ} {z : ℝ}
    (h : Budget W μ k z) (hf : ∀ b ∈ F, b.card = k) :
    ∑ S ∈ W, μ S * (contained F S).card ≤ F.card * z := by
  have cmp : (∑ b ∈ F, ∑ S ∈ W.filter (fun S => b ⊆ S), μ S) ≤ F.card * z := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul F
      (fun b => ∑ S ∈ W.filter (fun S => b ⊆ S), μ S) z (fun b hb => h b (hf b hb))
  calc
    _ = ∑ S ∈ W, ∑ b ∈ F, if b ⊆ S then μ S else 0 := by
      apply sum_congr rfl
      intro S _
      unfold contained
      rw [← sum_boole (α := ℝ), mul_sum]
      simp
    _ = ∑ b ∈ F, ∑ S ∈ W.filter (fun S => b ⊆ S), μ S := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ _ := cmp


theorem mean_rule {W X Y Z : Catalog} {μ : Board → ℝ}
    (pos : ∀ S ∈ W, 0 ≤ μ S) {a b c : ℝ}
    (hx : ∑ S ∈ W, μ S*(contained X S).card ≤ a)
    (hy : ∑ S ∈ W, μ S*(contained Y S).card ≤ b)
    (hz : ∑ S ∈ W, μ S*(contained Z S).card ≤ c) :
    ∑ S ∈ W, μ S*S.card ≤ (∑ S ∈ W, μ S*(remove X Y Z S).card) + (a+b+c) := by
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (add_le_add hx hy) hz))
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro S hs
  rw [← mul_add, ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pos S hs)
  exact_mod_cast remove_cost X Y Z S

variable {n B L : ℕ} (E : Encoding n B L)
variable {K C a b c : ℝ} {W : Catalog} {μ : Board → ℝ}
variable {F : Menu} {G H : Board → Menu}

def expense (n B L : ℕ) (C K a b c : ℝ) : ℝ :=
  192*C*n*L*(K/B^2+a) + 221184*C*n*L^2*(K/B^2+b) +
    73728*C*n^2*L^2*(K/B^2+c)

theorem mean_bound (bp : 0 < B) (hn : 0 < n)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ c)
    (hf : Light K a F) (hg : ∀ U ∈ E.triples, Light K b (G U))
    (hh : ∀ U ∈ E.triples, Light K c (H U))
    (pos : ∀ S ∈ W, 0 ≤ μ S)
    (h₃ : Budget W μ 3 (C/(n:ℝ)^3))
    (h₅ : Budget W μ 5 (C/(n:ℝ)^5))
    (h₆ : Budget W μ 6 (C/(n:ℝ)^6)) :
    ∑ S ∈ W, μ S*S.card ≤ (∑ S ∈ W, μ S*(retain E F G H S).card) +
      expense n B L C K a b c := by
  have hj : (E.grid.card:ℝ) ≤ (n:ℝ)^2 := by rw [sq]; exact_mod_cast E.grid_card
  have he : (0:ℝ) < n := by exact_mod_cast hn
  apply mean_rule pos
  · refine (hit_mean (F:=zone E E.grid F) h₃
      (fun T ht => (E.shape T (zone_mem E ht).1).2)).trans ?_
    have bound := (zone_card E bp hk ha hf E.grid).trans
      (mul_le_mul_of_nonneg_right hj (show 0 ≤ cap n B L K a by unfold cap; positivity))
    apply (mul_le_mul_of_nonneg_right bound
      (by positivity : 0 ≤ C/(n:ℝ)^3)).trans
    unfold cap
    apply le_of_eq
    field_simp
    ring
  · refine (hit_mean (F:=joins E 5 id G) h₅ (fun _ ht => joins_size E ht)).trans ?_
    have bound := joins_card E 5 (A:=id) bp hk hb (by norm_num : (0:ℝ) ≤ 3)
      hg (fun T ht => by simp [(E.shape T ht).2])
    apply (mul_le_mul_of_nonneg_right bound
      (by positivity : 0 ≤ C/(n:ℝ)^5)).trans
    unfold charge cap
    apply le_of_eq
    field_simp
    ring
  · refine (hit_mean (F:=joins E 6 (fun _ => E.grid) H) h₆
      (fun _ ht => joins_size E ht)).trans ?_
    have bound := joins_card E 6 (A:=fun _ => E.grid) bp hk hd
      (by positivity : 0 ≤ (n:ℝ)^2) hh (fun _ _ => hj)
    apply (mul_le_mul_of_nonneg_right bound
      (by positivity : 0 ≤ C/(n:ℝ)^6)).trans
    unfold charge cap
    apply le_of_eq
    field_simp
    ring

end Layers
end Reveal
