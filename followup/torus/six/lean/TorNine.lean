import TorThree

/-! The two digits of y in a 3 by 9 torus. -/
namespace TorusSix

def digit (p : Pt) : ℤ := p.2 / 3

lemma next_digit {p q : Pt} {u : ℤ} (h : p.2%3 = q.2%3)
    (k : u ≡ digit q - digit p [ZMOD 3]) :
    3*u ≡ q.2-p.2 [ZMOD 9] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp k
  unfold digit at ht
  exact Int.modEq_iff_dvd.mpr ⟨t,by omega⟩

variable {S : Board}

lemma Cap.row (h : Cap 3 9 S) (i : ℤ) : (slice S Prod.snd 3 i).card ≤ 4 := by
  let T := slice S Prod.snd 3 i
  have hg : Cap 3 9 T := h.sub (slice_sub _ _ _ _)
  have he : ∀ p ∈ T, ∀ q ∈ T, p.2%3 = q.2%3 :=
    fun _ hp _ hq => (mem_slice.mp hp).2.trans (mem_slice.mp hq).2.symm
  apply planar_four (X:=Prod.fst) (Y:=digit)
  · intro a j
    apply (hg.sub (slice_sub _ _ _ _)).bound
    intro p hp q hq r hr
    simp only [mem_slice] at hp hq hr
    exact ⟨a,3,⟨digit q - digit p,slope_step (hq.2.trans hp.2.symm),
      next_digit (he p hp.1 q hq.1) (Int.ModEq.refl _)⟩,
      digit r - digit p,slope_step (hr.2.trans hp.2.symm),
      next_digit (he p hp.1 r hr.1) (Int.ModEq.refl _)⟩
  · intro j
    apply (hg.sub (slice_sub _ _ _ _)).bound
    intro p hp q hq r hr
    simp only [mem_slice] at hp hq hr
    have e : ∀ q ∈ T, digit q % 3 = j → q.2 % 9 = p.2 % 9 := by
      intro z hz hq'
      have hu := he p hp.1 z hz
      have hv := hp.2
      unfold digit at hq' hv
      omega
    exact horizontal 3 (e q hq.1 hq.2) (e r hr.1 hr.2)

lemma Cap.separate (h : Cap 3 9 S) (hc : 5 ≤ S.card)
    {p q : Pt} (hp : p ∈ S) (hq : q ∈ S)
    (hx : p.1 % 3 = q.1 % 3) (hy : p.2 % 3 = q.2 % 3) : p = q :=
  h.pencils.separate h.row hc hp hq hx hy

end TorusSix
