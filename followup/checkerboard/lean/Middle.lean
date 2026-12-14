import Segments
open MeasureTheory intervalIntegral
namespace Board
noncomputable section

theorem four_segments {P Q : ℝ → ℝ}
    (hp : Continuous P) (hq : Continuous Q) (hc : Covers P Q)
    (h k p : ℝ) (hh : 0 < h) (mid : 2*k = 1+p) (lo : h/2 ≤ p) (hi : k+h ≤ 1) :
    h ≤ prim P (k+h) - prim P (k-h) + (prim Q (p+h/2) - prim Q (p-h/2)) +
      ((prim Q (1-h/2) - prim Q (1-2*h)) + (prim Q 1 - prim Q (1-3*h/2)))/3 := by
  have j0 := segment hp hq hc (k-h) k (k+h) (k+h/2) h 1 (-1/2) (1/2) (3/2)
    p (p+h/2) (1-2*h) (1-h/2) hh (by norm_num)
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith)
    (by refine ⟨?_,?_,?_,?_⟩ <;> linarith)
    (by refine ⟨?_,?_,?_,?_⟩ <;> ring)
  have j1 := segment hp hq hc (k-h/2) k (k+h) k h (1/2) (-1) (-1/2) (3/2)
    (p+h/2) p (1-3*h/2) 1 hh (by norm_num)
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith)
    (by refine ⟨?_,?_,?_,?_⟩ <;> linarith)
    (by refine ⟨?_,?_,?_,?_⟩ <;> ring)
  have j2 := segment hp hq hc (k-h) (k-h/2) (k+h) k h (1/2) (-1) (-1/2) (3/2)
    p (p-h/2) (1-2*h) (1-h/2) hh (by norm_num)
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith)
    (by refine ⟨?_,?_,?_,?_⟩ <;> linarith)
    (by refine ⟨?_,?_,?_,?_⟩ <;> ring)
  have j3 := segment hp hq hc (k-h) k (k+h/2) k h 1 (-1/2) (1/2) (3/2)
    (p-h/2) p (1-3*h/2) 1 hh (by norm_num)
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith)
    (by refine ⟨?_,?_,?_,?_⟩ <;> linarith)
    (by refine ⟨?_,?_,?_,?_⟩ <;> ring)
  linarith only [j0,j1,j2,j3]

theorem prim_mono {Q : ℝ → ℝ} (hq : Continuous Q) (pos : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ Q x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 1) : prim Q a ≤ prim Q b := by
  have h : 0 ≤ span a b Q := integral_nonneg hb (fun t ht => pos t ⟨ha.trans ht.1,ht.2.trans hc⟩)
  rw [primitive hq] at h
  linarith

theorem middle (r : Root) {P Q : ℝ → ℝ}
    (hp : Continuous P) (hq : Continuous Q) (hc : Covers P Q)
    (pos : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ Q x) :
    h r ≤ prim P (d r) - prim P (c r) + (prim Q (f r) - prim Q (e r)) +
       (prim Q 1 - prim Q (g r)) := by
  have a := mass_balance r
  have b := hpos r
  have j := mpos r
  have l : h r/2 ≤ p r := by
    unfold h p
    linarith [mul_lt_mul_of_pos_right (coeffs r).2.1 j]
  have k := four_segments hp hq hc (h r) (c r+h r) (p r) b
    (by unfold c; linarith) l (by unfold c; linarith)
  rw [show c r+h r+h r = d r by linarith [c_d r],add_sub_cancel_right] at k
  have gl : 0 ≤ g r := by
    unfold g
    exact add_nonneg (ppos r).le (mul_nonneg (by linarith [(coeffs r).2.2.2.1]) j.le)
  have gh := support_high r
  have u := prim_mono hq pos gl gh (by linarith)
  have v := prim_mono hq pos gl (b:=1-3*h r/2) (by linarith) (by linarith)
  have w := prim_mono hq pos (a:=1-h r/2) (b:=1) (by linarith) (by linarith) le_rfl
  have z := prim_mono hq pos gl (b:=1) (by linarith) le_rfl
  unfold f e
  linarith only [k,u,v,w,z]

end
end Board
