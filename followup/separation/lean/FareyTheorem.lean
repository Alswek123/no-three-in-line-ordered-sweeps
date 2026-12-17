import FareyRare

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Main theorem for a finite law. The angular height band, the bound on
each specified tuple, and the absence of four collinear points are explicit
hypotheses. The sampling argument supplying them is outside this file. -/

theorem one_label_unique {n : ℕ} (h : 2 ≤ n)
    {W : Finset Board} {μ : Board → ℝ}
    (hg : ∀ S ∈ W, S ⊆ grid n) (hf : ∀ S ∈ W, FourFree S)
    (hband : ∀ S ∈ W, Bands n (levels n) S)
    (hp : ∀ S ∈ W, 0 < μ S) (mass : ∑ S ∈ W, μ S = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (h3 : Budget W μ 3 (C/(n:ℝ)^3))
    (h5 : Budget W μ 5 (C/(n:ℝ)^5))
    (h6 : Budget W μ 6 (C/(n:ℝ)^6)) :
    ∃ S ∈ W, ∃ R ⊆ S, FourFree R ∧
      Far n (n/(levels n)^6) (n^2/(levels n)^6) R ∧
      Wide n (n/(levels n)^3) R ∧ Rare n R ∧
      ∑ A ∈ W, μ A * A.card ≤ (R.card : ℝ) + 512256*C*n/(levels n) := by
  have hn : 0 < n := by omega
  let L := levels n
  have e : n^2 < 2^L := Nat.lt_pow_succ_log_self (by decide) (n^2)
  have a : n ≤ n^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hn
  have r : n < 2^L := lt_of_le_of_lt a e
  have hl : 2 ≤ L := by
    by_contra! h0
    have t : 2^L ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have s : n/L^6 < 2^L := lt_of_le_of_lt (Nat.div_le_self _ _) r
  have t : n^2/L^6 < 2^L := lt_of_le_of_lt (Nat.div_le_self _ _) e
  let F := keep n L (n/L^6) (n^2/L^6) (n/L^3)
  let M := ∑ A ∈ W, μ A * A.card
  let price : ℝ := 512256*C*n/L
  have cost := keep_cost (L := L) hn (by omega) (fun S hS => (hp S hS).le) hC h3 h6 h5
  have mean : (∑ S ∈ W, μ S * M) ≤ ∑ S ∈ W, μ S * ((F S).card + price) := by
    simp only [mul_add,sum_add_distrib,← sum_mul,mass,one_mul]
    exact cost
  have hw : W.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at mass
    exact zero_ne_one mass
  obtain ⟨S,hS,h0⟩ := exists_le_of_sum_le hw mean
  have sub : F S ⊆ S := keep_sub _ _ _ _ _ _
  obtain ⟨f,v,w⟩ := keep_valid (Y := n/L^3) r s t (Nat.div_le_div_right a)
    (hg S hS) (hf S hS)
  have b : Bands n L (F S) := fun p c oc => hband S hS p c (oc.mono sub)
  exact ⟨S,hS,F S,sub,f,v,w,v.dichotomy hn hl w b,le_of_mul_le_mul_left h0 (hp S hS)⟩

/-- In the upper-height specialization no two different triples are parallel.
The quantifiers range over every coding, including every ordering. -/
theorem direction_case {n : ℕ} (h : 2 ≤ levels n) (hn : 0 < n)
    {S : Board} (a : Far n (n/(levels n)^6) (n^2/(levels n)^6) S)
    (b : ∀ p c, Occurs n S p c → n*(levels n)^8 ≤ (height c.v)^2)
    {p q : Vec} {c e : Code} (v : Occurs n S p c) (u : Occurs n S q e)
    (d : sites p c ≠ sites q e) : det c.v e.v ≠ 0 :=
  a.directions hn h b v q e u d

/-- The lower-height specialization rules out a repeated shape. -/
theorem shape_case {n : ℕ} (h : 2 ≤ levels n) (hn : 0 < n)
    {S : Board} (a : Far n (n/(levels n)^6) (n^2/(levels n)^6) S)
    (w : Wide n (n/(levels n)^3) S)
    (b : ∀ p c, Occurs n S p c → (height c.v)^2*(levels n)^14 ≤ n)
    {p q : Vec} {c e : Code} (v : Occurs n S p c) (u : Occurs n S q e)
    (d : sites p c ≠ sites q e) : det c.u e.u ≠ 0 :=
  a.shapes hn h w b v q e u d

end Separation
