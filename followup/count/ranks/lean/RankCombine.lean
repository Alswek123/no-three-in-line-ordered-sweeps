import RankFamily
import RankLocal

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! Reassemble the line tests and the adaptive entropy charges.
There is a separate cutoff on each line. -/
variable {V I : Type} [Fintype V] [DecidableEq V]

def contribution (M : Menu) (p : V → ℝ) (q : V → V → ℝ)
    (s : Finset V) : ℝ :=
  ∑ y, p y*(∑ z, ∑ x, trigger M (q y) s y z x)

theorem work_le (M : Menu) (p : V → ℝ) (q : V → V → ℝ)
    (G : V → V → Prop) (s : Finset V)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y z, 0 ≤ q y z)
    (hg : ∀ x y, G x y → x ≠ y) :
    paid s (work M p q G) ≤ contribution M p q s := by
  have H (y z x : V) : 0 ≤ p y*trigger M (q y) s y z x := by
    apply mul_nonneg (hp y)
    unfold trigger
    split
    · exact mul_nonneg (hq y z) (M.paid (hq y x))
    exact le_rfl
  unfold paid contribution
  simp_rw [mul_sum]
  have e := rotate s (fun y z x => work M p q G x y z)
  rw [← e]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun y _ _ => sum_nonneg fun z _ => sum_nonneg fun x _ => H y z x))
  apply sum_le_sum
  intro y hy
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun z _ _ => sum_nonneg fun x _ => H y z x))
  apply sum_le_sum
  intro z hz
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun x _ _ => H y z x))
  apply sum_le_sum
  intro x hx
  unfold work success
  split
  next h =>
    rw [trigger,if_pos ⟨hy,hz,hx,hg _ _ h.2.1,(hg _ _ h.1).symm,hg _ _ h.2.2⟩,
      mul_one,mul_assoc]
  next => rw [mul_zero];exact H y z x

def estimate (M : Menu) (p : V → ℝ) (G : V → V → Prop)
    (h v : ℝ) (s : Finset V) : ℝ :=
  3*v^2*(∑ x ∈ s, M.b (small p h x))-2*v^3-
    6*v*pairs s (fun x => M.b (small p h x)) (exception G)

theorem recent_bound (L : Atlas V I) (M : Menu) (F : Family V)
    (A : Finset V) (G : V → V → Prop) (h v : I → ℝ)
    {k : ℝ} (hk : 0 ≤ k) (h1 : k ≤ 1)
    (hh : ∀ i ∈ L.J, 0 ≤ h i ∧ h i ≤ M.cut M.n ∧ 0 ≤ v i)
    (hg : ∀ x y, G x y → x ≠ y)
    (ht : ∀ x y, G x y → k*F.prob A y ≤ F.nextProb A x y ∧
      k*F.prob A x ≤ F.nextProb A y x) :
    k^2*(∑ i ∈ L.J, estimate M (F.prob A) G (h i) (v i) (L.line i)) ≤
      F.recent (mark M L F) A := by
  unfold Family.recent mark
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=L.J)]
  apply sum_le_sum
  intro i hi
  obtain ⟨u,c,w⟩ := hh i hi
  exact (local_charge M _ _ G _ _ (L.line i) (F.nn A) hk h1 u c ht w).trans
    (by simpa only [contribution,mul_sum,Family.nextProb] using
      (work_le M (F.prob A) (F.nextProb A) G (L.line i) (F.nn A)
        (fun y => F.nn (insert y A)) hg))

theorem weighted_reveal (L : Atlas V I) (M : Menu) (F : Family V)
    (G : Finset V → V → V → Prop) (h v : I → ℝ)
    {k : ℝ} (hk : 0 ≤ k) (h1 : k ≤ 1)
    (hh : ∀ i ∈ L.J, 0 ≤ h i ∧ h i ≤ M.cut M.n ∧ 0 ≤ v i)
    (hg : ∀ A x y, G A x y → x ≠ y)
    (ht : ∀ A x y, G A x y → k*F.prob A y ≤ F.nextProb A x y ∧
      k*F.prob A x ≤ F.nextProb A y x)
    (hl : L.legal F) {j : ℕ} (hj : j+2 < F.m) :
    ((j:ℝ)+1)*k^2*F.expect j (fun A => ∑ i ∈ L.J,
      estimate M (F.prob A) (G A) (h i) (v i) (L.line i)) ≤
    F.expect (j+1) (Z M F) - F.expect (j+2) (Z M F) := by
  apply le_trans _ (adaptive_loss M hl hj)
  rw [mul_assoc,← F.expect_scale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact F.expect_mono j fun A _ =>
    recent_bound L M F A (G A) h v hk h1 hh (hg A) (ht A)

end Ranked
end Reveal
