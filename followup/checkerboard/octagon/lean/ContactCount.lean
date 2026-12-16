import ContactAlign

namespace ContactBoard
open Board Board.Profile Prellberg Prellberg.Conic CheckSquare
noncomputable section
open scoped Classical

variable {m n : ℕ} {r : Root} {u : Profile} {T : Finset Point}

def inMask (u : Profile) (z : ℝ) (m : ℕ) (q : Point) := q ∈ mask u z m

theorem retained (f : Fit (alpha r) m n)
    (h : T ⊆ octagon m ⌊(2*m:ℝ)/alpha r⌋₊) :
    count (T.image (embed m n)) (core u n (2/(m:ℝ))) ≤
      count T (inMask u (alpha r) m) := by
  unfold count
  rw [Finset.filter_image,Finset.card_image_of_injective _ (embed_inj m n)]
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨a,mask_mem f (h a) b⟩

/-- A uniform estimate on the number of points of any legal octagon set
that are absent from the fixed polygons on the very same lattice. -/
theorem mask_discard (hu : u.Exact r) (hm : 1 ≤ m)
    (h : T ⊆ octagon m ⌊(2*m:ℝ)/alpha r⌋₊) (l : noThree T) :
    (max 0 ((T.card:ℝ)-count T (inMask u (alpha r) m)-432))^2 ≤
      768000*m*(2*(m:ℝ)-T.card+4) := by
  let n := oddSide (alpha r) m
  have f : Fit (alpha r) m n := fit r hm
  let e := (1-(m:ℤ))%2
  let S := T.image (embed m n)
  have he : e=0 ∨ e=1 := by unfold e;omega
  have d : S ⊆ cells n e := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact embed_sub f.room f.odd (h hp)
  have c : S.card=T.card := Finset.card_image_of_injective _ (embed_inj m n)
  have b := discard hu f.side he d (embed_legal m n l) (by positivity : 0 ≤ 2/(m:ℝ))
  rw [c] at b
  have h1 : 96*(n:ℝ)*(2/(m:ℝ)) ≤ 384 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [f.upper]
  have h2 : (n:ℝ)*alpha r + 17/(10*n) - T.card ≤ 2*(m:ℝ)-T.card+4 := by
    have y : 17/(10*(n:ℝ)) ≤ 2 := by
      have hv : 1 ≤ (n:ℝ) := by exact_mod_cast f.side
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith only [(abs_le.mp f.shift).2,y]
  have sz : T.card ≤ 2*m :=
    (bound h l).trans ((O_le_F (alpha r) m).trans (rowBound m))
  have nn : 0 ≤ 2*(m:ℝ)-T.card+4 := by
    linarith only [show (T.card:ℝ) ≤ 2*m by exact_mod_cast sz]
  have p : count S (core u n (2/(m:ℝ))) ≤ count T (inMask u (alpha r) m) :=
    retained f h
  refine le_trans ?_ (b.trans ?_)
  · exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith only [h1,p])) 2
  refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [f.upper]) nn

theorem compare (hu : u.Exact r) (hm : 1 ≤ m) :
    (max 0 ((O (alpha r) m:ℝ)-M u (alpha r) m-432))^2 ≤
      768000*m*(2*(m:ℝ)-O (alpha r) m+4) := by
  obtain ⟨T,h,l,c⟩ := isMax (octagon m ⌊(2*m:ℝ)/alpha r⌋₊)
  have p : count T (inMask u (alpha r) m) ≤ M u (alpha r) m := by
    unfold count M
    refine Nat.cast_le.mpr (bound (by intro t ht; exact (Finset.mem_filter.mp ht).2) ?_)
    intro a ha b hb c hc
    exact l a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 c (Finset.mem_filter.mp hc).1
  unfold O
  rw [← c]
  refine le_trans ?_ (mask_discard hu hm h l)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith only [p])) 2

#print axioms ContactBoard.mask_discard
#print axioms ContactBoard.compare
end
end ContactBoard
