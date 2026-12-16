import NoFillSlices

namespace NoFill
open Prellberg.Conic Finset
noncomputable section
open scoped Classical

variable {z t : ℝ} {a b k m : ℕ} {T : Finset Point} {w : Point → ℝ}

def innerSet (z : ℝ) (m : ℕ) (T : Finset Point) :=
  T.filter (fun p => mid z m (rad m p.1))
def outerSet (z : ℝ) (m : ℕ) (T : Finset Point) :=
  T.filter (fun p => ¬mid z m (rad m p.1))

theorem Full.inside (h : Full z m t T w) (p : Point) (hp : p ∈ innerSet z m T) :
    mid z m (rad m p.1) ∧ mid z m (rad m p.2) ∧
    (U m p ∈ central z m ∨ V p ∈ central z m) := by
  obtain ⟨f,g⟩ := mem_filter.mp hp
  rcases h.sites p f with d|⟨l,_⟩
  · exact d
  rcases l with ⟨v,_⟩|⟨v,_⟩
  · exact False.elim (not_le.mpr v g.1)
  exact False.elim (not_le.mpr v g.2)

theorem Full.outside (h : Full z m t T w) (p : Point) (hp : p ∈ outerSet z m T) :
    mix z m (rad m p.1) (rad m p.2) ∧
    U m p ∈ window z m t \ central z m ∧ V p ∈ window z m t \ central z m := by
  obtain ⟨f,g⟩ := mem_filter.mp hp
  exact (h.sites p f).resolve_left (fun k => g k.1)

theorem Full.inner_mass (h : Full z (2*b) t T w) (c : Cut z b a k) :
    ∑ p ∈ innerSet z (2*b) T, w p=4*(k:ℝ) := by
  let f := fun x => if mid z (2*b) x then (1:ℝ) else 0
  have e := h.by_x f
  rw [radial_even] at e
  unfold f at e
  simp only [mul_ite,mul_one,mul_zero] at e
  rw [c.middle_sum (fun _ => 1),sum_const,block_card,nsmul_eq_mul] at e
  rw [innerSet,sum_filter]
  linarith only [e]

theorem Full.outer_mass (h : Full z (2*b) t T w) (c : Cut z b a k) :
    ∑ p ∈ outerSet z (2*b) T, w p=8*(a:ℝ) := by
  have s : ∑ p ∈ innerSet z (2*b) T, w p + ∑ p ∈ outerSet z (2*b) T, w p =
      ∑ p ∈ T, w p := sum_filter_add_sum_filter_not _ _ _
  rw [h.inner_mass c,h.total] at s
  push_cast at s
  have f : (b:ℝ)=(k:ℝ)+2*a := by exact_mod_cast c.total
  linarith only [s,f]

theorem Full.bound_k {e : ℕ} (h : Full z (2*b) t T w) (c : Cut z b a k)
    (d : Center z b e) : k ≤ 2*e := by
  have l := central_cap h.pack (show innerSet z (2*b) T ⊆ T from filter_subset _ _)
    (fun p hp => (h.inside p hp).2.2)
  rw [d.card,h.inner_mass c] at l
  exact_mod_cast (show (k:ℝ) ≤ 2*e by linarith only [l])

end
end NoFill
