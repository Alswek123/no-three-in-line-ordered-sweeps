import GrowthCost

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

variable {V : Type} [Fintype V] [DecidableEq V] {U : Finset V} {p : V → ℝ}
  {n r j : ℕ} {t : ℝ} {F : Family V}

omit [DecidableEq V] in
/-- The light-mass bound charges only sites in the pool. -/
theorem pool_entropy (hn : ∀ x, 0 ≤ p x) (hu : ∑ x, p x = 1)
    (hz : ∀ x, x ∉ U → p x = 0) {D : ℝ} (hd : 0 < D) (ht : 0 < t) :
    entropy p ≤ (U.card:ℝ) * D - Real.log t +
      (Real.log t - Real.log D) * smallMass p t := by
  let a (x : V) := if p x ≤ t then p x else 0
  have e : smallMass p t = ∑ x ∈ U, a x := by
    rw [sum_subset (subset_univ U) (fun x _ hx => by simp [a,hz x hx])]
    rw [smallMass,light,sum_filter]
  have h (x : V) : -(p x * Real.log (p x)) ≤
      D - Real.log t * p x + (Real.log t - Real.log D) * a x := by
    unfold a
    split
    next hx =>
      rcases (hn x).eq_or_lt with hv|hv
      · rw [← hv]
        simpa using hd.le
      linarith [log_tangent hv hd]
    next hx =>
      have hh := Real.log_le_log ht (not_le.mp hx).le
      linarith [mul_le_mul_of_nonneg_right hh (hn x)]
  have v := sum_le_sum (s := U) fun x _ => h x
  have u : ∑ x ∈ U, p x = 1 := by
    rwa [sum_subset (subset_univ U) (fun x _ hx => hz x hx)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,u,mul_one,
    sum_const,nsmul_eq_mul,sum_subset (subset_univ U) (fun x _ hx => by simp [hz x hx])] at v
  rw [e]
  exact v

omit [DecidableEq V] in
theorem pool_light (hn : 0 < n) (hr : 0 < r)
    (hc : U.card ≤ n*r) (ht : 0 < t) (hd : -Real.log t ≤ Real.log n + 3/4*Real.log r)
    (hp : ∀ x, 0 ≤ p x) (hu : ∑ x, p x = 1) (hz : ∀ x, x ∉ U → p x = 0) :
    entropy p ≤ Real.log n + 3/4*Real.log r + 1 +
      (Real.log r/4) * smallMass p t := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  let D := ((n:ℝ)*r)⁻¹
  have dp : 0 < D := by unfold D; positivity
  have du : (U.card:ℝ)*D ≤ 1 := by
    have z : (U.card:ℝ) ≤ (n:ℝ)*r := by exact_mod_cast hc
    exact (mul_le_mul_of_nonneg_right z dp.le).trans (mul_inv_cancel₀ (by positivity)).le
  have e := pool_entropy hp hu hz dp ht
  have l : Real.log D = -(Real.log n + Real.log r) := by
    rw [show D = ((n:ℝ)*r)⁻¹ from rfl,Real.log_inv,Real.log_mul np.ne' rp.ne']
  rw [l] at e
  have q : smallMass p t ≤ 1 := (sum_le_sum_of_subset_of_nonneg
    (f := p) (subset_univ (light p t)) (fun x _ _ => hp x)).trans hu.le
  linarith only [e,du,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr q)]

theorem avg_pool (hn : 0 < n) (hr : 0 < r)
    (hc : U.card ≤ n*r) (ht : 0 < t) (hd : -Real.log t ≤ Real.log n + 3/4*Real.log r)
    (hs : ∀ T ∈ F.sets, T ⊆ U) (hj : j < F.m) :
    F.avgH j ≤ Real.log n + 3/4*Real.log r + 1 +
      (Real.log r/4) * F.expect j (fun A => smallMass (F.prob A) t) := by
  have z (A : Finset V) (x : V) (hx : x ∉ U) : F.prob A x = 0 := by
    have hh : ¬ 0 < F.count (insert x A) := by
      intro he
      obtain ⟨T,hT,hs'⟩ := F.support.mp he
      exact hx (hs T hT (hs' (mem_insert_self _ _)))
    have he := le_antisymm (le_of_not_gt hh) (F.nonneg (insert x A))
    simp [Family.prob,Family.hits,he]
  have a := F.expect_mono j (f := F.localH)
    (g := fun A => Real.log n + 3/4*Real.log r + 1 +
      (Real.log r/4) * smallMass (F.prob A) t)
    fun A ha => pool_light hn hr hc ht hd (F.nn A) (F.norm ha hj) (z A)
  rw [F.expect_add,F.expect_const hj.le,F.expect_scale] at a
  exact a

structure PoolBound (F : Family V) (n r : ℕ) (S t W : ℝ) : Prop where
  large : 5500 ≤ Real.log r
  first : ∀ {j}, j < F.m → F.avgH j ≤ Real.log n + Real.log r + 1
  many : ∀ {j}, j < F.m →
    Real.log n + Real.log r + 1 - Real.log r/64 ≤ F.avgH j →
    7/8 ≤ F.expect j (fun A => smallMass (F.prob A) t)
  density : Real.log r ≤ 260 * (n:ℝ)^2 * S
  damping : 16*(n:ℝ)*W ≤ 1

theorem for_pool (hn : 0 < n) (hr : 5500 ≤ Real.log r)
    (hc : U.card ≤ n*r) (hs : ∀ T ∈ F.sets, T ⊆ U) :
    PoolBound F n r (Grid.total n (Grid.levels r)) (Grid.t n (Grid.levels r)) (Grid.W n) := by
  have rp : 0 < r := by have := Grid.big hr; omega
  obtain ⟨hl,hu⟩ := Grid.level_bounds hr
  have ht : 0 < Grid.t n (Grid.levels r) := by unfold Grid.t; positivity
  have hd : -Real.log (Grid.t n (Grid.levels r)) ≤ Real.log n + 3/4*Real.log r := by
    rw [Grid.t,one_div,Real.log_inv,neg_neg,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    have a := Real.log_le_sub_one_of_pos (show 0 < (32:ℝ) by norm_num)
    have b : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ (Grid.levels r:ℝ) by positivity)]
  have a : 0 ≤ Real.log r := by linarith
  refine ⟨hr,?_,?_,?_,?_⟩
  · intro j hj
    have q := F.expect_mono j (f := fun A => smallMass (F.prob A) (Grid.t n (Grid.levels r)))
      (g := fun _ => 1) fun A ha =>
        (sum_le_sum_of_subset_of_nonneg (f := F.prob A) (subset_univ _)
          (fun x _ _ => F.nn A x)).trans (F.norm ha hj).le
    rw [F.expect_const hj.le] at q
    linarith only [avg_pool hn rp hc ht hd hs hj,mul_le_mul_of_nonneg_left q a]
  · intro j hj hi
    by_contra! hh
    linarith only [avg_pool hn rp hc ht hd hs hj,hi,hr,mul_le_mul_of_nonneg_left hh.le a]
  · linarith [Grid.volume hn (Grid.levels r)]
  · unfold Grid.W
    field_simp

end Shuffle
end Reveal
