import CSqAsymp
import Conic
/-! Nonzero doubled areas of triangles in an arbitrary lattice set. -/
namespace TorusCount
open TorusSix Finset Prellberg
noncomputable section
open scoped Classical
variable {p a q r L d h n m k : ℕ} {e : ℤ} {S : Board}

def areaPairs (m : ℕ) (S : Board) : Pairs :=
  (S ×ˢ S).filter fun t => t.1 ≠ t.2 ∧
    ∃ R ∈ S, t.1 ≠ R ∧ t.2 ≠ R ∧ Conic.det t.1 t.2 R ≠ 0 ∧
      (m:ℤ) ∣ Conic.det t.1 t.2 R

lemma det_dvd {P Q R : Pt} (h : Collinear m m P Q R) :
    (m:ℤ) ∣ Conic.det P Q R := by
  obtain ⟨u,v,⟨s,h1,h2⟩,t,h3,h4⟩ := line_iff.mpr h
  have he := (h1.mul h4).sub (h3.mul h2)
  rw [show u*s*(v*t) - u*t*(v*s) = 0 by ring] at he
  exact Int.modEq_zero_iff_dvd.mp he.symm

lemma gives_area (h : Conic.noThree S) (m : ℕ) :
    bad m m S ⊆ areaPairs m S := by
  intro u hu
  obtain ⟨a,b,R,hR,ne1,ne2,line⟩ := mem_filter.mp hu
  obtain ⟨c,d⟩ := mem_product.mp a
  exact mem_filter.mpr ⟨a,b,R,hR,ne1,ne2,
    h u.1 c u.2 d R hR b ne1 ne2,det_dvd line⟩

theorem finite_area (hm : 0 < m) (h : Conic.noThree S) :
    (S.card:ℝ) ≤ m + m.divisors.card * Real.sqrt ((S.card:ℝ)+(areaPairs m S).card) := by
  exact (square m hm S).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add le_rfl (by exact_mod_cast card_le_card (gives_area h m)))) (Nat.cast_nonneg _)))

theorem area_exists (hm : 0 < m) (h : Conic.noThree S)
    (gt : (m:ℝ) + m.divisors.card * Real.sqrt S.card < S.card) :
    ∃ P ∈ S, ∃ Q ∈ S, ∃ R ∈ S, P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧
      Conic.det P Q R ≠ 0 ∧ (m:ℤ) ∣ Conic.det P Q R := by
  have ne : areaPairs m S ≠ ∅ := by
    intro he
    have hu := finite_area hm h
    rw [he,card_empty,Nat.cast_zero,add_zero] at hu
    exact not_le.mpr gt hu
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr ne
  obtain ⟨a,b,R,hR,u,v,w,d⟩ := mem_filter.mp ht
  obtain ⟨hP,hQ⟩ := mem_product.mp a
  exact ⟨t.1,hP,t.2,hQ,R,hR,b,u,v,w,d⟩

/-- No size restriction on the coordinates. The same cutoff works for
every modulus in the specified interval. -/
theorem all_areas (q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    ∃ T : ℕ, ∀ S : Finset (ℤ × ℤ), T < S.card → Conic.noThree S →
      ∀ m : ℕ, 0 < m → (q+1)*m ≤ q*S.card →
        S.card^(2*k-1) < (areaPairs m S).card^k ∧
        (∀ e : ℤ, Mono S e → S.card^(2*k-1) < (areaPairs (2*m) S).card^k) := by
  refine ⟨cutoff (scale q) k,?_⟩
  intro S ht hs m hm hi
  have hu := all_lengths hq hk ht hm hi
  exact ⟨hu.1.trans_le (Nat.pow_le_pow_left (card_le_card (gives_area hs m)) k),
    fun e he => (hu.2 e he).trans_le (Nat.pow_le_pow_left (card_le_card (gives_area hs (2*m))) k)⟩

end
end TorusCount
