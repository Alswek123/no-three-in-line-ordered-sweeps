import CGridGap
/-! A single surplus parameter works for all effective lengths in the specified window. -/
namespace TorusCount
open TorusSix Finset Prellberg
noncomputable section
open scoped Classical
variable {p a q r L d h n m k : ℕ} {e : ℤ} {S : Board}

open Board

lemma height_odd (o : Root) (hc : Choice L q) (hL : 0 < L)
    (hm : 3 ≤ m) (odd : m%2=1) (low : n ≤ L*m) (hw : (m:ℝ) ≤ (alpha o - 1/L)*n)
    (he : e=0 ∨ e=1) (sub : S ⊆ cells n e) (ok : Rectangle.lines S)
    (hs : near (alpha o) n q S) : (q+1)*m ≤ q*(support m S).card := by
  rcases le_total m n with h|h
  · exact odd_blocks o hc hm h odd low he sub ok hs
  · rw [intact sub h]
    exact almost_all o hc hL hw hs

lemma height_even (o : Root) (hc : Choice L q) (hL : 0 < L)
    (hm : 3 ≤ m) (hw : (m:ℝ) ≤ (alpha o - 1/L)*n)
    (sub : S ⊆ cells n e) (ok : Rectangle.lines S)
    (hs : near (alpha o) n q S) : (q+1)*m ≤ q*(support (2*m) S).card := by
  rcases le_total (2*m) n with h|h
  · have hu := even_floor (by omega : 0 < m) h sub ok (tall o hc hs)
    have ht : 8 ≤ q := by have := hc.room;omega
    nlinarith [Nat.mul_le_mul_left q hu,Nat.mul_le_mul_right m ht]
  · rw [intact sub h]
    exact almost_all o hc hL hw hs

lemma variable_exponent (hk : 0 < k) (low : n ≤ L*m) (hl : L^(4*k-2) ≤ m) {B : ℕ}
    (hs : m^(2*(2*k)-1) < B^(2*k)) : n^(2*k-1) < B^k := by
  by_contra! h
  have h1 := Nat.pow_le_pow_left h 2
  rw [← pow_mul,← pow_mul,mul_comm k 2,show (2*k-1)*2=4*k-2 by omega] at h1
  have h2 := Nat.pow_le_pow_left low (4*k-2)
  rw [mul_pow] at h2
  have h3 := h1.trans (h2.trans (Nat.mul_le_mul_right _ hl))
  rw [← pow_succ',show 4*k-2+1=2*(2*k)-1 by omega] at h3
  exact not_le.mpr hs h3

def start (L q k : ℕ) : ℕ :=
  L*(3+L^(4*k-2)+cutoff (scale q) (2*k))

lemma near_both (o : Root) (hc : Choice L q) (hL : 0 < L)
    (hk : 0 < k) (hn : start L q k < n) (low : n ≤ L*m)
    (hw : (m:ℝ) ≤ (alpha o - 1/L)*n)
    (he : e=0 ∨ e=1) (sub : S ⊆ cells n e) (ok : Rectangle.lines S)
    (hs : near (alpha o) n q S) :
    (m%2=1 → n^(2*k-1) < (bad m m (support m S)).card^k) ∧
      n^(2*k-1) < (bad (2*m) (2*m) (support (2*m) S)).card^k := by
  have hd : 3+L^(4*k-2)+cutoff (scale q) (2*k) < m :=
    lt_of_mul_lt_mul_left (hn.trans_le low) (Nat.zero_le L)
  have hm : 3 ≤ m := by omega
  have hl : L^(4*k-2) ≤ m := by omega
  have ha : cutoff (scale q) (2*k) < m := by omega
  have hq : 0 < q := by have := hc.room; omega
  have hk' : 0 < 2*k := by omega
  constructor
  · intro odd
    have hi := height_odd o hc hL hm odd low hw he sub ok hs
    exact variable_exponent hk low hl (square_many hq hk' ha hi)
  · have hi := height_even o hc hL hm hw sub ok hs
    exact variable_exponent hk low hl (colour_many hq hk' ha (mono_image sub m) hi)

end
end TorusCount
