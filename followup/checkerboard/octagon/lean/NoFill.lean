import NoFillEdge
import NoFillSites

namespace NoFill
open Prellberg Prellberg.Conic Board Board.Profile CheckSquare Finset
noncomputable section
open scoped Classical

variable {r : Root} {u : Profile} {z t : ℝ} {a b k e m : ℕ}
  {T : Finset Point} {w : Point → ℝ}

theorem even_impossible (h : Full z (2*b) t T w) (hb : 2 ≤ b)
    (sub : central z (2*b) ⊆ window z (2*b) t) : False := by
  obtain ⟨a,k,c⟩ := exists_cut h.hz hb
  obtain ⟨e,f⟩ := exists_center h.hz (show 1 ≤ b by omega)
  let S := outerSet z (2*b) T
  let Q := augmented (2*b) S w (central z (2*b))
  let C := 2*(a:ℝ)*b-(a:ℝ)^2+b*e
  let D := ((e:ℝ)*(12*(b:ℝ)^2+(e:ℝ)^2-1)+2*b*(4*(b:ℝ)^2-1)-
    2*k*(3*(b:ℝ)^2+(k:ℝ)^2-1))/12
  have F : Frame b e a k (2*a+e) := ⟨c.total,c.inner,f.odd,h.bound_k c f,rfl⟩
  have A := aug_sum w sub (fun p hp => (h.outside p hp).2)
  have d : Distribution (window z (2*b) t) Q (2*a+e) C D := by
    refine ⟨fun i _ => aug_cap h.pack (show S ⊆ T from filter_subset _ _) _ i,?_,?_,?_⟩
    · have p := A (fun _ => 1)
      simp only [one_add_one_eq_two,mul_one,←sum_mul,h.outer_mass c,sum_const,
        nsmul_eq_mul,f.card] at p
      unfold Q S
      push_cast
      linarith only [p]
    · have p := A (fun j => (j:ℝ))
      rw [h.first_sum c,f.sum] at p
      unfold Q S C
      linarith only [p]
    have p := A (fun j => (j:ℝ)^2)
    rw [h.second_sum c,f.sq] at p
    unfold Q S D
    linarith only [p]
  apply contradiction h.hz F d _ f.lower rfl
  · unfold D;ring
  push_cast;ring

theorem cannot_fill (hu : u.Exact r) (hm : 3 ≤ m)
    (s : T ⊆ ContactBoard.mask u (alpha r) m) (p : Packing m T w)
    (q : ∑ x ∈ T, w x=2*(m:ℝ)) : False := by
  have hm1 : 1 ≤ m := by omega
  have f (x : Point) (hx : x ∈ T) : x ∈ square m :=
    (mem_filter.mp (mem_filter.mp (s hx)).1).1
  have a : Full (gamma u) m (m/alpha r) T w := by
    refine ⟨hm1,(constants hu).1,p,q,fun _ hx => site_of hu hm1 (s hx),?_,?_⟩
    · intro x hx
      simpa only [block,zero_add] using (mem_product.mp (f x hx)).1
    intro x hx
    simpa only [block,zero_add] using (mem_product.mp (f x hx)).2
  rcases (show ∃ b, m=2*b ∨ m=2*b+1 from ⟨m/2, by omega⟩) with ⟨b,rfl|rfl⟩
  · exact even_impossible a (by omega) (subwindow (scale_of hu hm1))
  exact odd_impossible a

theorem fractional_strict (hu : u.Exact r) (hm : 3 ≤ m)
    (s : T ⊆ ContactBoard.mask u (alpha r) m) (p : Packing m T w) :
    ∑ x ∈ T, w x < 2*(m:ℝ) := by
  apply lt_of_le_of_ne _ (cannot_fill hu hm s p)
  have f (x : Point) (hx : x ∈ T) : x.1 ∈ block 0 m := by
    have a : x ∈ square m := (mem_filter.mp (mem_filter.mp (s hx)).1).1
    simpa only [block,zero_add] using (mem_product.mp a).1
  calc
    _ = ∑ i ∈ block 0 m, line T w Prod.fst i := (sum_fiberwise_of_maps_to f w).symm
    _ ≤ ∑ _i ∈ block 0 m, (2:ℝ) := sum_le_sum fun i _ => p.col i
    _ = _ := by rw [sum_const,nsmul_eq_mul,block_card,mul_comm]

theorem mask_strict (hu : u.Exact r) (hm : 3 ≤ m) :
    ContactBoard.M u (alpha r) m < 2*m := by
  obtain ⟨S,s,h,c⟩ := isMax (ContactBoard.mask u (alpha r) m)
  have e := fractional_strict hu hm s (packing_unit m h)
  rw [sum_const,nsmul_eq_mul,mul_one,c] at e
  unfold ContactBoard.M
  exact_mod_cast e

#print axioms NoFill.fractional_strict
#print axioms NoFill.mask_strict

end
end NoFill
