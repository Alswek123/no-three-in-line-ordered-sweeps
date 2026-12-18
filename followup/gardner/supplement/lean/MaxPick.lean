import MaxHit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

namespace MCap
open Finset
noncomputable section

lemma miss_bound {n l : ℕ} (hn : 0 < n) (B : Finset Pt) (hb : B.Nonempty)
    (W : ℕ → Finset Pt) (hw : ∀ i, W i ⊆ B)
    (large : 2 * Real.log n * B.card < ∑ i ∈ range l, ((W i).card : ℝ)) :
    (↑(Fintype.piFinset (fun i : Fin l => B \ W i)).card : ℝ) <
      (B.card:ℝ)^l / (n:ℝ)^2 := by
  have b : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  have np : (0:ℝ) < n := by exact_mod_cast hn
  let v (i : ℕ) : ℝ := -((W i).card : ℝ) / B.card
  have bound (i : ℕ) : (↑(B \ W i).card:ℝ) ≤ B.card * Real.exp (v i) := by
    rw [card_sdiff (hw i), Nat.cast_sub (card_le_card (hw i))]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v i)) b.le)
    unfold v
    rw [mul_add,mul_div_cancel₀ _ b.ne']
    linarith
  have vs : ∑ i ∈ range l, v i < -(2 * Real.log n) := by
    simp only [v,div_eq_mul_inv,← sum_mul,sum_neg_distrib]
    rw [←div_eq_mul_inv, div_lt_iff₀ b]
    linarith only [large]
  rw [Fintype.card_piFinset, Fin.prod_univ_eq_prod_range (fun i => (B \ W i).card), Nat.cast_prod]
  calc
    _ ≤ ∏ i ∈ range l, (B.card:ℝ)*Real.exp (v i) :=
      prod_le_prod (fun _ _ => by positivity) (fun i _ => bound i)
    _ = (B.card:ℝ)^l * Real.exp (∑ i ∈ range l, v i) := by
      rw [prod_mul_distrib,prod_const,card_range,Real.exp_sum]
    _ < (B.card:ℝ)^l * Real.exp (-(2*Real.log n)) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr vs) (by positivity)
    _ = _ := by rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log np,sq,div_eq_mul_inv]

theorem select_shifts {n l : ℕ} (hn : 0 < n) (B : Finset Pt) (hb : B.Nonempty)
    (W : Pt → ℕ → Finset Pt) (hw : ∀ z i, W z i ⊆ B) (X : Finset ℤ)
    (large : ∀ z ∈ board n, z.1 ∉ X →
      2 * Real.log n * B.card < ∑ i ∈ range l, ((W z i).card : ℝ)) :
    ∃ A : ℕ → Pt, (∀ i < l, A i ∈ B) ∧
      ∀ z ∈ board n, z.1 ∉ X → ∃ i < l, A i ∈ W z i := by
  let bad (z : Pt) : Finset (Fin l → Pt) :=
    if z.1 ∈ X then ∅ else Fintype.piFinset fun i : Fin l => B \ W z i
  let allA := Fintype.piFinset fun _i : Fin l => B
  have b : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have pos : (board n).Nonempty := card_pos.mp (by rw [board_card]; positivity)
  have few (z : Pt) (hz : z ∈ board n) : ((bad z).card:ℝ) < (B.card:ℝ)^l / (n:ℝ)^2 := by
    unfold bad
    split
    · simp only [card_empty,Nat.cast_zero]; positivity
    · next e => exact miss_bound hn B hb (W z) (hw z) (large z hz e)
  have total : (↑((board n).biUnion bad).card:ℝ) < allA.card := by
    calc
      _ ≤ ∑ z ∈ board n, ((bad z).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ < ∑ _z ∈ board n, (B.card:ℝ)^l / (n:ℝ)^2 := sum_lt_sum_of_nonempty pos few
      _ = allA.card := by
        rw [sum_const, nsmul_eq_mul, board_card, Nat.cast_pow,mul_div_cancel₀ _ (by positivity)]
        simp [allA]
  have ex : ∃ a ∈ allA, a ∉ (board n).biUnion bad := by
    by_contra! h
    exact not_le_of_gt total (Nat.cast_le.mpr (card_le_card h))
  obtain ⟨a,ha,out⟩ := ex
  have good := Fintype.mem_piFinset.mp ha
  let A (i : ℕ) : Pt := if h : i < l then a ⟨i,h⟩ else 0
  refine ⟨A,fun i hi => by simpa only [A,dif_pos hi] using good ⟨i,hi⟩,?_⟩
  intro z hz zx
  by_contra! e
  apply out
  refine mem_biUnion.mpr ⟨z,hz,?_⟩
  unfold bad
  rw [if_neg zx]
  apply Fintype.mem_piFinset.mpr
  intro i
  exact mem_sdiff.mpr ⟨good i, by simpa only [A,dif_pos i.isLt,Fin.eta] using e i i.isLt⟩

variable {p q m n : ℕ}

lemma Frame.npos (f : Frame p n) : 0 < n :=
  lt_of_lt_of_le (by have := f.pos; positivity) f.lo

theorem finish_of_mass (h : Good p q m) (f : Frame p n) (X : Finset ℤ)
    (large : ∀ z ∈ board n, z.1 ∉ X →
      2 * Real.log n * (box p n).card <
        ∑ t ∈ range (2*m), ((wins p q m n z t).card : ℝ)) :
    minimum n ≤ 2*m*p^2 + 2*X.card := by
  classical
  obtain ⟨A,ha,hit⟩ := select_shifts f.npos (box p n) (box_nonempty f) (wins p q m n)
    (fun _ _ => filter_subset _ _) X large
  let S := (labels p q m).image (site p q m A)
  have hs : S ⊆ board n := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [mem_labels] at hi
    exact site_board h f A hi (ha _ hi.1)
  have cover : ∀ z ∈ board n, z.1 ∉ X → Covered S z := by
    intro z hz out
    obtain ⟨i,_,hi⟩ := hit z hz out
    exact win_covered h hi
  obtain ⟨T,ht,card⟩ := finish hs (raw_cap h A) X cover
  exact (minimum_le ht).trans (card.trans (Nat.add_le_add_right
    (card_image_le.trans (labels_card p q m)) _))

end
end MCap
