import GridNearby
import Mathlib.Data.Finset.Card

namespace GridDensity
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- Every step removes exactly the endpoints of 25 pairs of one displacement.
Different steps can reuse a displacement but cannot use a removed site. -/
def Groups (s : Finset Site) (D : ℤ) : ℕ → Prop
  | 0 => True
  | k+1 => ∃ (d : Site) (p : Finset Site),
      d ≠ 0 ∧ |d.1| ≤ D ∧ |d.2| ≤ D ∧ p.card = 25 ∧ p ⊆ starts s d ∧
      Disjoint p (moved p d) ∧ p ∪ moved p d ⊆ s ∧ (p ∪ moved p d).card = 50 ∧
      Groups (s \ (p ∪ moved p d)) D k

lemma restrict_legal {s r : Finset Site} (l : Legal s) (sub : r ⊆ s) : Legal r := by
  exact fun x hx y hy z hz => l x (sub hx) y (sub hy) z (sub hz)

lemma take_pairs {s : Finset Site} (l : Legal s) {d : Site} (hd : d ≠ 0)
    (h : 25 ≤ mult s d) :
    ∃ p : Finset Site, p.card = 25 ∧ p ⊆ starts s d ∧ Disjoint p (moved p d) ∧
      p ∪ moved p d ⊆ s ∧ (p ∪ moved p d).card = 50 := by
  obtain ⟨p,hp,hc⟩ := exists_subset_card_eq (show 25 ≤ (starts s d).card from h)
  have sub : moved p d ⊆ moved (starts s d) d := image_mono (fun x => x+d) hp
  have disj : Disjoint p (moved p d) := (matching l _ hd).mono hp sub
  refine ⟨p,hc,hp,disj,Subset.trans (union_subset_union hp sub) (endpoints l _ hd).1,?_⟩
  rw [card_union_of_disjoint disj,moved_card,hc]

theorem extract (s t : Finset Site) (D : ℤ) (bx : Box t D) (k : ℕ) (l : Legal s)
    (ok : ∀ r ⊆ s, s.card ≤ r.card + 50*k → Many r t) :
    Groups s D k := by
  induction k generalizing s with
  | zero => trivial
  | succ k ih =>
    obtain ⟨a,ha,z,hz,haz,w⟩ := ok s (Subset.refl _) (by omega)
    have hn := sub_ne_zero.mpr haz
    obtain ⟨p,hc,hp,disj,sub,cnt⟩ := take_pairs l hn w
    obtain ⟨ha0,ha1,ha2,ha3⟩ := bx a ha
    obtain ⟨hz0,hz1,hz2,hz3⟩ := bx z hz
    refine ⟨a-z,p,hn,?_,?_,hc,hp,disj,sub,cnt,?_⟩
    · simp only [Prod.fst_sub,abs_le]; omega
    · simp only [Prod.snd_sub,abs_le]; omega
    · apply ih _ (restrict_legal l sdiff_subset)
      intro r hr h
      refine ok r (Subset.trans hr sdiff_subset) ?_
      have u := card_le_card sub
      rw [card_sdiff sub] at h
      omega

end GridDensity
