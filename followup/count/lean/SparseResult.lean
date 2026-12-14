import BudgetLog
import SupportCost

open Finset
noncomputable section
namespace Reveal

theorem sparse_count : sparseStatement := by
  intro n m hn hm h
  have hg := Grid.big (by linarith : 5500 ≤ Real.log n)
  have hmn : m ≤ n := by
    have b : (m:ℝ)^2 ≤ (n:ℝ)^2 := by
      linarith only [h,sq_nonneg (m:ℝ), mul_le_mul_of_nonneg_left hn (sq_nonneg (m:ℝ))]
    have t : m^2 ≤ n^2 := by exact_mod_cast b
    nlinarith
  let U : Finset (Site n) := univ
  let C := 1024*(1+Real.log n)
  have heq : U.card = n^2 := by simp [U,Site,sq]
  have hp : 0 < U.card := by rw [heq];positivity
  have hN : 2*m ≤ U.card := by rw [heq]; nlinarith
  have hc : Sparse.Charges U C := by
    unfold C
    refine ⟨by linarith,?_⟩
    rw [heq,Nat.cast_pow]
    linarith only [Sparse.triangle_bound n]
  have hb : 4*C*(m:ℝ)^2 ≤ U.card := by
    rw [heq,Nat.cast_pow]
    unfold C
    linarith only [h]
  have hane : (boards n m).Nonempty := by
    have z := Sparse.nonempty hc hp hN hb le_rfl
    unfold Sparse.a at z
    change (inside U m).Nonempty
    apply card_pos.mp
    exact_mod_cast z
  have hmemb : ∀ T ∈ boards n m, T.card = m ∧ legalSet T := fun _ ht => (mem_inside.mp ht).2
  refine ⟨hane,sparse_upper hn hm (by omega) _ hane hmemb,?_⟩
  have he := Sparse.total_log hc hp hN hb le_rfl
  have hb' : costOn U m = logCost n m := by unfold costOn; rw [heq]; rfl
  rw [hb',heq,Nat.cast_pow] at he
  unfold C at he
  have x : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hy : 0 ≤ (m:ℝ)*(m-1)*(m-2) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  linarith only [he,mul_le_mul_of_nonneg_right hn hy,hy]

theorem dense_count : denseStatement := by
  intro n m hn hm h U hd
  have hg := Grid.big (by linarith : 5500 ≤ Real.log n)
  have hmn : m ≤ n := by
    have b : (m:ℝ)^2 ≤ (n:ℝ)^2 := by
      linarith only [h,sq_nonneg (m:ℝ), mul_le_mul_of_nonneg_left hn (sq_nonneg (m:ℝ))]
    have t : m^2 ≤ n^2 := by exact_mod_cast b
    nlinarith
  let C := 16384*(1+Real.log n)
  have hp : 0 < U.card := by nlinarith
  have hN : 2*m ≤ U.card := by nlinarith
  have hd' : (n:ℝ)^2 ≤ 4*U.card := by exact_mod_cast hd
  have hc : Sparse.Charges U C := by
    unfold C
    refine ⟨by linarith,?_⟩
    have hq := pow_le_pow_left₀ (sq_nonneg (n:ℝ)) hd' 2
    have hh : 0 ≤ 1+Real.log n := by linarith
    linarith only [Sparse.triangle_bound n,mul_le_mul_of_nonneg_left hq hh]
  have hb : 4*C*(m:ℝ)^2 ≤ U.card := by
    unfold C
    linarith only [h,hd']
  have ha : (inside U m).Nonempty := by
    have z := Sparse.nonempty hc hp hN hb le_rfl
    unfold Sparse.a at z
    apply card_pos.mp
    exact_mod_cast z
  refine ⟨ha,dense_upper hn hm (by omega) hd _ ha (fun _ ht => mem_inside.mp ht),?_⟩
  have he := Sparse.total_log hc hp hN hb le_rfl
  unfold C at he
  have x : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hy : 0 ≤ (m:ℝ)*(m-1)*(m-2) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  by_cases q : 0 ≤ costOn U m
  · linarith only [he,mul_le_mul_of_nonneg_right hn hy,hy,mul_le_mul_of_nonneg_right hd' q]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_le.mp q).le)
      (by have hv := mul_le_mul_of_nonneg_right hn hy; linarith only [hv,hy])

theorem colour_size {n e : ℕ} (hn : 2 ≤ n) (he : e < 2) :
    n^2 ≤ 4*(colour n e).card := by
  let f (v : Fin (n/2) × Fin n) : Site n :=
    (⟨2*v.1.val + (e + v.2.val)%2, by omega⟩,v.2)
  have hf : ∀ v ∈ univ, f v ∈ colour n e := by
    intro v _
    exact mem_filter.mpr ⟨mem_univ _, by unfold f; dsimp; omega⟩
  have hi : Set.InjOn f (↑(univ : Finset (Fin (n/2) × Fin n))) := by
    intro v _ w _ eq
    have h := congrArg (fun z : Site n => z.1.val) eq
    have j := congrArg Prod.snd eq
    exact Prod.ext (Fin.ext (by dsimp [f] at h;omega)) j
  have c := card_le_card_of_injOn f hf hi
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at c
  have hq : n ≤ 4*(n/2) := by omega
  nlinarith only [Nat.mul_le_mul_right n hq,c]

theorem colour_count : colourStatement := by
  intro n m e he hn hm h
  have hg := Grid.big (by linarith : 5500 ≤ Real.log n)
  exact dense_count n m hn hm h _ (colour_size (by omega) he)

end Reveal
