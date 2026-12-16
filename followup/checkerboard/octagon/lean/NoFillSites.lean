import NoFillScale

namespace NoFill
open Board Board.Profile Prellberg Prellberg.Conic Finset
noncomputable section

variable {r : Root} {u : Profile} {m : ℕ}

theorem site_of (h : u.Exact r) (hm : 1 ≤ m) {p : Point}
    (hc : p ∈ ContactBoard.mask u (alpha r) m) :
    Site (gamma u) m (m/alpha r) p := by
  classical
  let t := (m:ℝ)/alpha r
  let z := gamma u
  let F := ContactBoard.atCell (alpha r) m
  have s : Scale u m t z := scale_of h hm
  have f (i : ℤ) : |F i| * t=rad m i := by
    rw [←abs_of_pos s.pos,←abs_mul]
    unfold F t ContactBoard.atCell rad coord
    have a := CheckSquare.alpha_pos r
    congr 1
    field_simp
    ring
  have hx : max |F p.1| |F p.2| * t=max (rad m p.1) (rad m p.2) := by
    rw [max_mul_of_nonneg _ _ s.pos.le,f,f]
  have hy : min |F p.1| |F p.2| * t=min (rad m p.1) (rad m p.2) := by
    rw [min_mul_of_nonneg _ _ s.pos.le,f,f]
  have w := norm_locus s (mem_filter.mp hc).2 hx hy
  rw [max_add_min] at w
  rcases w with ⟨l,v,a,b⟩|⟨l,v,a,b⟩
  · obtain ⟨l1,l2⟩ := le_min_iff.mp l
    obtain ⟨v1,v2⟩ := max_le_iff.mp v
    refine Or.inl ⟨⟨l1,v1⟩,⟨l2,v2⟩,?_⟩
    rcases projected m p with ⟨e,_⟩|⟨e,_⟩
    · left; rw [central,in_band,e]; exact ⟨a,b⟩
    right; rw [central,in_band,e]; exact ⟨a,b⟩
  right
  constructor
  · obtain ⟨e1,f1⟩ := rad_off s.rate s.side p.1
    obtain ⟨e2,f2⟩ := rad_off s.rate s.side p.2
    rcases le_total (rad m p.1) (rad m p.2) with h|h
    · rw [max_eq_right h] at l
      rw [min_eq_left h] at v
      exact .inl ⟨lt_of_le_of_ne v e1,lt_of_le_of_ne l (Ne.symm f2)⟩
    rw [max_eq_left h] at l
    rw [min_eq_right h] at v
    exact .inr ⟨lt_of_le_of_ne l (Ne.symm f1),lt_of_le_of_ne v e2⟩
  rcases projected m p with ⟨e,f⟩|⟨e,f⟩
  · exact ⟨out_level s (e.symm ▸ a),out_level s (f.symm ▸ b)⟩
  exact ⟨out_level s (f.symm ▸ b),out_level s (e.symm ▸ a)⟩

end
end NoFill
