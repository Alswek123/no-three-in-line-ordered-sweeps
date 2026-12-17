import WinExpand

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Local parity moments with a unique representative of length at most 4D. -/
variable {E V : Type*} [DecidableEq V] {D : ℕ} {A : E → Finset V} {s : E → ℝ}

def Short (A : E → Finset V) (D : ℕ) (S : Finset V) : Prop :=
  ∃ F : Finset E, F.card ≤ 4*D ∧ bd A F = S

def mom (A : E → Finset V) (D : ℕ) (s : E → ℝ) (S : Finset V) : ℝ :=
  if h : Short A D S then ∏ i ∈ h.choose, s i else 0

theorem repr (s : E → ℝ) (h : Expands A D) (F : Finset E) (hf : F.card ≤ 4*D) :
    mom A D s (bd A F) = ∏ i ∈ F, s i := by
  have hr : Short A D (bd A F) := ⟨F, hf, rfl⟩
  unfold mom
  rw [dif_pos hr, short_unique h hr.choose_spec.1 hf hr.choose_spec.2]

theorem norm (s : E → ℝ) (h : Expands A D) : mom A D s ∅ = 1 := by
  simpa using repr s h ∅ (by simp)

theorem edge (s : E → ℝ) (h : Expands A D) (hd : 0 < D) (i : E) :
    mom A D s (A i) = s i := by
  simpa using repr s h {i} (by rw [card_singleton]; omega)

theorem from_ne {S : Finset V} (hn : mom A D s S ≠ 0) : Short A D S := by
  by_contra hm
  simp [mom, hm] at hn

theorem centered (s : E → ℝ) (h : Expands A D) (ha : ∀ i, (A i).card = 3)
    (v : V) : mom A D s {v} = 0 := by
  by_contra hn
  obtain ⟨F, hf, hb⟩ := from_ne hn
  have hd : (bd A F).card = 1 := by rw [hb, card_singleton]
  have hne : F.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, bd_empty, card_empty] at hd
    omega
  have hc := h F hne (by omega)
  have hp := card_pos.mpr hne
  obtain ⟨i,hi⟩ := card_eq_one.mp (show F.card = 1 by omega)
  rw [hi, bd_single, ha] at hd
  omega

theorem compose (h : Expands A D) (hs : ∀ i, s i * s i = 1)
    {X Y : Finset V} (hx : mom A D s X ≠ 0) (hy : mom A D s Y ≠ 0)
    (hb : (X ∆ Y).card ≤ 2*D) :
    mom A D s (X ∆ Y) = mom A D s X * mom A D s Y := by
  classical
  obtain ⟨F,hf,rfl⟩ := from_ne hx
  obtain ⟨G,hg,rfl⟩ := from_ne hy
  rw [← bd_delta] at hb ⊢
  have h1 := delta_le F G
  have h2 := short_of_small h _ (by omega) hb
  rw [repr s h _ h2, repr s h _ hf, repr s h _ hg, sign_delta hs]

theorem shift (h : Expands A D) (hs : ∀ i, s i * s i = 1) (hd : 0 < D)
    (i : E) (X : Finset V) (hx : X.card ≤ 2*D) (hb : (X ∆ A i).card ≤ 2*D) :
    mom A D s (X ∆ A i) = mom A D s X * s i := by
  have hi : mom A D s (A i) ≠ 0 := by
    rw [edge s h hd]
    intro he
    have h1 := hs i
    rw [he,zero_mul] at h1
    norm_num at h1
  by_cases nz : mom A D s X = 0
  · rw [nz,zero_mul]
    by_contra hn
    have c := compose h hs hn hi (by simpa using hx)
    rw [symmDiff_symmDiff_cancel_right, nz] at c
    exact mul_ne_zero hn hi c.symm
  · rw [compose h hs nz hi hb, edge s h hd]

theorem block (h : Expands A D) (hs : ∀ i, s i * s i = 1)
    (X Y Z : Finset V) (hx : X.card ≤ D) (hz : Z.card ≤ D)
    (hxy : mom A D s (X ∆ Y) ≠ 0) (hyz : mom A D s (Y ∆ Z) ≠ 0) :
    mom A D s (X ∆ Z) = mom A D s (X ∆ Y) * mom A D s (Y ∆ Z) := by
  have he : (X ∆ Y) ∆ (Y ∆ Z) = X ∆ Z := by
    rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]
  have h1 := delta_le X Z
  exact he ▸ compose h hs hxy hyz (by rw [he]; omega)

end Bundles
end Reveal
