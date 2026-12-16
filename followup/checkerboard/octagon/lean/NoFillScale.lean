import NoFillZones

namespace NoFill
open Board Board.Profile ContactBoard Prellberg Prellberg.Conic Finset
noncomputable section

variable {r : Root} {u : Profile} {m : ℕ} {t z : ℝ}

structure Scale (u : Profile) (m : ℕ) (t z : ℝ) : Prop where
  side : 1 ≤ m
  pos : 0 < t
  rate : Rate z
  a : (1-u.p)*t=(m:ℝ)/2
  b : u.h*t=z*m/2
  g : u.g=1-u.p-u.h

theorem scale_of (h : u.Exact r) (hm : 1 ≤ m) :
    Scale u m (m/alpha r) (gamma u) := by
  obtain ⟨f,g,i⟩ := constants h
  have p := CheckSquare.alpha_pos r
  have p1 : 0 < 1-u.p := by linarith only [p,i]
  refine ⟨hm,by positivity,f,?_,?_,g⟩
  · rw [i]; field_simp; ring
  rw [i,gamma]
  field_simp
  exact Or.inl (by ring)

theorem subwindow (s : Scale u m t z) : central z m ⊆ window z m t := by
  intro i hi
  rw [central,in_band] at hi
  rw [window,in_band]
  have a := mul_le_mul_of_nonneg_right u.bp.1 s.pos.le
  have b := mul_le_mul_of_nonneg_right u.bp.2 s.pos.le
  have c := mul_le_mul_of_nonneg_right u.bh.2 s.pos.le
  constructor <;> linarith only [a,b,c,s.pos,s.a,s.b,hi.1,hi.2]

def away (z : ℝ) (m : ℕ) (t j : ℝ) : Prop :=
  t-(m:ℝ)/2+z*m/2 ≤ j ∧ j ≤ t ∧
    (j ≤ (m:ℝ)/2-z*m/4 ∨ (m:ℝ)/2+z*m/4 ≤ j)

theorem out_level (s : Scale u m t z) {j : ℤ} (h : away z m t j) :
    j ∈ window z m t \ central z m := by
  obtain ⟨lo,hi⟩ := central_off s.rate s.side j
  rw [mem_sdiff,window,central,in_band,in_band]
  exact ⟨⟨h.1,h.2.1⟩,by rcases h.2.2 with b|b <;> intro i <;>
    first | exact lo (le_antisymm b i.1) | exact hi (le_antisymm i.2 b)⟩

theorem norm_locus (s : Scale u m t z) {x y R S : ℝ}
    (h : u.Locus (1-R) (1-S)) (hx : R*t=x) (hy : S*t=y) :
    (low z m ≤ y ∧ x ≤ high z m ∧ (m:ℝ)/2-z*m/4 ≤ x+y ∧ x+y ≤ (m:ℝ)/2+z*m/4) ∨
    (high z m ≤ x ∧ y ≤ low z m ∧ away z m t (x+y) ∧ away z m t (x-y)) := by
  have l (v w : ℝ) (i : v ≤ w) := mul_le_mul_of_nonneg_right i s.pos.le
  obtain ⟨_,sy,su,H|H⟩ := h
  · obtain ⟨cx,dy,ep,fp⟩ := H
    unfold Board.Profile.c at cx
    unfold Board.Profile.d at dy
    unfold Board.Profile.e at ep
    unfold Board.Profile.f at fp
    left
    unfold low high
    refine ⟨?_,?_,?_,?_⟩ <;>
      linarith only [hx,hy,s.a,s.b,l _ _ cx,l _ _ dy,l _ _ ep,l _ _ fp]
  obtain ⟨_,xc,yd,h,fd,gd⟩ := H
  unfold Board.Profile.c at xc
  unfold Board.Profile.d at yd
  unfold Board.Profile.e Board.Profile.f at h
  unfold Board.Profile.f at fd
  rw [s.g] at gd
  right
  unfold low high away
  refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,Or.inl ?_⟩⟩
  · linarith only [hx,l _ _ xc,s.a,s.b]
  · linarith only [hy,l _ _ yd,s.a,s.b]
  · linarith only [hx,hy,s.a,s.b,l _ _ gd,l _ _ sy]
  · linarith only [hx,hy,l _ _ su]
  · rcases h with h|h
    · right; linarith only [hx,hy,s.a,s.b,l _ _ h]
    left; linarith only [hx,hy,s.a,s.b,l _ _ h]
  · linarith only [hx,hy,s.a,s.b,l _ _ gd]
  · linarith only [hx,hy,l _ _ su,l _ _ sy]
  linarith only [hx,hy,s.a,s.b,l _ _ fd]

end
end NoFill
