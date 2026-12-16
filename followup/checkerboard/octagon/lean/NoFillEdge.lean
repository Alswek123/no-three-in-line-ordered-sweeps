import NoFillParts

namespace NoFill
open Prellberg.Conic Finset
noncomputable section
open scoped Classical

variable {z t : ℝ} {a b k m : ℕ} {T : Finset Point} {w : Point → ℝ}

theorem Full.edge_sum (h : Full z (2*b) t T w) (f : ℝ → ℝ) (g : ℤ → ℝ)
    (h0 : ∀ x, mid z (2*b) x → f x=0)
    (h1 : ∀ p ∈ outerSet z (2*b) T,
      g (U (2*b) p)+g (V p)=2*(f (rad (2*b) p.1)+f (rad (2*b) p.2))) :
    ∑ p ∈ outerSet z (2*b) T, w p*(g (U (2*b) p)+g (V p)) =
      16*∑ i ∈ block 0 b, f (half i) := by
  have e := h.by_both f
  rw [radial_even] at e
  calc
    _ = 2*∑ p ∈ T, w p*(f (rad (2*b) p.1)+f (rad (2*b) p.2)) := by
      rw [outerSet,sum_filter,mul_sum]
      apply sum_congr rfl
      intro p hp
      by_cases d : mid z (2*b) (rad (2*b) p.1)
      · obtain ⟨x,y,_⟩ := h.inside p (mem_filter.mpr ⟨hp,d⟩)
        rw [if_neg (not_not.mpr d),h0 _ x,h0 _ y,add_zero,mul_zero,mul_zero]
      rw [if_pos d,h1 p (mem_filter.mpr ⟨hp,d⟩)]
      ring
    _ = _ := by rw [e];ring

theorem sum_projection (m : ℕ) (p : Point) :
    (U m p:ℝ)+(V p:ℝ)=2*max (rad m p.1) (rad m p.2) := by
  rcases projected m p with ⟨a,b⟩|⟨a,b⟩ <;>
    linarith only [a,b,max_add_min (rad m p.1) (rad m p.2)]

theorem sq_projection (m : ℕ) (p : Point) :
    (U m p:ℝ)^2+(V p:ℝ)^2=2*((rad m p.1)^2+(rad m p.2)^2) := by
  unfold U V rad coord ContactBoard.a ContactBoard.b
  push_cast
  simp only [sq_abs]
  ring

theorem Full.first_sum (h : Full z (2*b) t T w) (c : Cut z b a k) :
    ∑ p ∈ outerSet z (2*b) T, w p*((U (2*b) p:ℝ)+(V p:ℝ))=
    16*((a:ℝ)*b-(a:ℝ)^2/2) := by
  rw [←c.sum_far]
  refine h.edge_sum _ (fun i => (i:ℝ)) (fun _ hx => if_neg (not_lt.mpr hx.2)) ?_
  intro p hp
  rw [sum_projection]
  have l := gap_pos h.hz h.side
  unfold farLin
  rcases (h.outside p hp).1 with ⟨x,y⟩|⟨x,y⟩
  · rw [if_neg (not_lt.mpr (x.trans l).le),if_pos y,zero_add,max_eq_right ((x.trans l).trans y).le]
  rw [if_pos x,if_neg (not_lt.mpr (y.trans l).le),add_zero,max_eq_left ((y.trans l).trans x).le]

theorem Full.second_sum (h : Full z (2*b) t T w) (c : Cut z b a k) :
    ∑ p ∈ outerSet z (2*b) T, w p*((U (2*b) p:ℝ)^2+(V p:ℝ)^2)=
    16*(((b:ℝ)*(4*(b:ℝ)^2-1)-k*(3*(b:ℝ)^2+(k:ℝ)^2-1))/12) := by
  rw [←c.sum_edge]
  refine h.edge_sum _ (fun i => (i:ℝ)^2) (fun _ hx => if_pos hx) ?_
  intro p hp
  rw [sq_projection]
  unfold edgeSq
  rcases (h.outside p hp).1 with ⟨x,y⟩|⟨x,y⟩
  · rw [if_neg (fun t => not_le.mpr x t.1),if_neg (fun t => not_le.mpr y t.2)]
  rw [if_neg (fun t => not_le.mpr x t.2),if_neg (fun t => not_le.mpr y t.1)]

end
end NoFill
