import FareyLabels

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Coordinate versions of the two special cases and of the main conclusion. -/

theorem raw_cases {n : ℕ} {R : Board} (hg : R ⊆ grid n)
    {p q r : Vec} {c : Code}
    (o : Occurs n R p c) (s : q = p + first c) (t : r = p + last c)
    (m : sites p c = {p,q,r}) (h : c.u.1 ≠ 0) :
    (UniqueAt n R p c Code.v → OnlyDirection R p q r) ∧
    (UniqueAt n R p c Code.u → OnlyRatio R p q r) := by
  constructor
  · intro u x y z b d
    obtain ⟨e,oe,sy,tz,w,h'⟩ := b.reduced hg
    have g : sites p c ≠ sites x e := by rw [m,w]; exact d
    rw [s,sy]
    exact dir_code o.1 oe.1 h h' (u _ _ oe g)
  · intro u x y z b d
    obtain ⟨e,oe,sy,tz,w,_⟩ := b.reduced hg
    have g : sites p c ≠ sites x e := by rw [m,w]; exact d
    rw [s,t,sy,tz,match_code o.1 oe.1]
    exact u _ _ oe g

theorem Rare.label {n : ℕ} {R : Board} (v : Rare n R) (hg : R ⊆ grid n) :
    UniqueLabel R := by
  intro p q r a
  obtain ⟨c,o,s,t,m,h⟩ := a.reduced hg
  obtain ⟨d,e⟩ := raw_cases hg o s t m h
  exact (v p c o).imp d e

theorem all_directions {n : ℕ} {R : Board} (hg : R ⊆ grid n)
    (h : 2 ≤ levels n) (hn : 0 < n)
    (a : Far n (n/(levels n)^6) (n^2/(levels n)^6) R)
    (b : ∀ p c, Occurs n R p c → n*(levels n)^8 ≤ (height c.v)^2)
    {p q r : Vec} (tr : Triple R p q r) : OnlyDirection R p q r := by
  obtain ⟨c,o,s,t,m,hu⟩ := tr.reduced hg
  exact (raw_cases hg o s t m hu).1 (a.directions hn h b o)

theorem all_ratios {n : ℕ} {R : Board} (hg : R ⊆ grid n)
    (h : 2 ≤ levels n) (hn : 0 < n)
    (a : Far n (n/(levels n)^6) (n^2/(levels n)^6) R)
    (w : Wide n (n/(levels n)^3) R)
    (b : ∀ p c, Occurs n R p c → (height c.v)^2*(levels n)^14 ≤ n)
    {p q r : Vec} (tr : Triple R p q r) : OnlyRatio R p q r := by
  obtain ⟨c,o,s,t,m,hu⟩ := tr.reduced hg
  exact (raw_cases hg o s t m hu).2 (a.shapes hn h w b o)

theorem grid_labels {n : ℕ} (h : 2 ≤ n)
    {W : Finset Board} {μ : Board → ℝ}
    (hg : ∀ S ∈ W, S ⊆ grid n) (hf : ∀ S ∈ W, FourFree S)
    (hband : ∀ S ∈ W, Bands n (levels n) S)
    (hp : ∀ S ∈ W, 0 < μ S) (mass : ∑ S ∈ W, μ S = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (h3 : Budget W μ 3 (C/(n:ℝ)^3))
    (h5 : Budget W μ 5 (C/(n:ℝ)^5))
    (h6 : Budget W μ 6 (C/(n:ℝ)^6)) :
    ∃ S ∈ W, ∃ R ⊆ S, FourFree R ∧
      Far n (n/(levels n)^6) (n^2/(levels n)^6) R ∧
      Wide n (n/(levels n)^3) R ∧ UniqueLabel R ∧
      ∑ A ∈ W, μ A * A.card ≤ (R.card : ℝ) + 512256*C*n/(levels n) := by
  obtain ⟨S,hs,R,hr,f,v,w,t,b⟩ := one_label_unique h hg hf hband hp mass hC h3 h5 h6
  exact ⟨S,hs,R,hr,f,v,w,t.label (hr.trans (hg S hs)),b⟩

end Separation
