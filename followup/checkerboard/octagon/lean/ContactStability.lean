import ContactCharge
import Octagon

namespace ContactBoard
noncomputable section
open Board Prellberg Prellberg.Conic CheckSquare
open scoped Classical

variable {n : ℕ} {e : ℤ} {u : Profile} {r : Root} {S : Finset Point} {s : ℝ}

/-- Throw away every point outside the contact polygons, and all sites
near a price transition. The remaining sites are a subset of the input. -/
theorem discard (hu : u.Exact r) (hn : 1 ≤ n) (he : e=0 ∨ e=1)
    (sub : S ⊆ cells n e) (hs : noThree S) (hs0 : 0 ≤ s) :
    (max 0 ((S.card:ℝ)-count S (core u n s)-96*n*s-48))^2 ≤
      384000*n*((n:ℝ)*alpha r + 17/(10*n) - S.card) := by
  let z := (S.card:ℝ)-count S (core u n s)-96*n*s-48
  have nn : 0 < (n:ℝ) := by positivity
  change (max 0 z)^2 ≤ _
  rcases le_total z 0 with h|h
  · have b := charge hu hn he sub hs hs0 (le_refl 0)
    have c : 0 ≤ (n:ℝ)*alpha r + 17/(10*n) - S.card := by linarith only [b]
    rw [max_eq_left h,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) c
  rw [max_eq_right h]
  let w := z/(192*(n:ℝ))
  have tr : (z-96*n*w)*w ≤ 1000*((n:ℝ)*alpha r + 17/(10*n) - S.card) :=
    charge hu hn he sub hs hs0 (by unfold w;positivity)
  have v := mul_le_mul_of_nonneg_left tr (show 0 ≤ 384*(n:ℝ) by positivity)
  rw [show 384*(n:ℝ)*((z-96*n*w)*w)=z^2 by unfold w;field_simp;ring] at v
  linarith only [v]

def restricted (u : Profile) (n : ℕ) (e : ℤ) (s : ℝ) :=
  most ((cells n e).filter (core u n s))

theorem kept_le (hu : u.Exact r) (hn : 1 ≤ n) (he : e=0 ∨ e=1)
    (sub : S ⊆ cells n e) (hs : noThree S) (hs0 : 0 ≤ s) :
    (max 0 ((S.card:ℝ)-restricted u n e s-96*n*s-48))^2 ≤
      384000*n*((n:ℝ)*alpha r + 17/(10*n) - S.card) := by
  have p : count S (core u n s) ≤ restricted u n e s := by
    unfold count restricted
    apply Nat.cast_le.mpr
    apply bound (Finset.filter_subset_filter _ sub)
    have h := Finset.filter_subset (core u n s) S
    intro a ha b hb c hc
    exact hs a (h ha) b (h hb) c (h hc)
  refine le_trans ?_ (discard hu hn he sub hs hs0)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith only [p])) 2

theorem upper (u : Profile) (n : ℕ) (e : ℤ) (s : ℝ) :
    restricted u n e s ≤ Dmono n e := by
  unfold restricted
  obtain ⟨T,sub,a,d⟩ := isMax ((cells n e).filter (core u n s))
  rw [← d]
  exact counted (sub.trans (Finset.filter_subset _ _)) a

theorem stability (hu : u.Exact r) (hn : 1 ≤ n) (he : e=0 ∨ e=1) (hs0 : 0 ≤ s) :
    (max 0 ((Dmono n e:ℝ)-restricted u n e s-96*n*s-48))^2 ≤
      384000*n*((n:ℝ)*alpha r + 17/(10*n) - Dmono n e) := by
  obtain ⟨T,h,a,d⟩ := isMax (cells n e)
  change (max 0 ((most (cells n e):ℝ)-restricted u n e s-96*n*s-48))^2 ≤
      384000*n*((n:ℝ)*alpha r + 17/(10*n) - most (cells n e))
  rw [← d]
  exact kept_le hu hn he h a hs0

#print axioms ContactBoard.discard
#print axioms ContactBoard.stability
end
end ContactBoard
