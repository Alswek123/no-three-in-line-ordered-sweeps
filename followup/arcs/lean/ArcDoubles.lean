import ArcBoard
import ArcTolls

noncomputable section
open Finset
namespace ArcLift.Repeated

variable {A B T : Board} {r : ℕ}

def Uniform (T : Board) : Prop :=
    ∀ s : ℤ, s = 1 ∨ s = -1 → ∃ t : ZMod 2, ∀ v ∈ T, (form s v : ZMod 2) = t

theorem single_moment (r : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (h : Uniform T) (inj : Set.InjOn (form s) T) :
    4*(T.card:ℝ)^3 ≤ ∑ v ∈ T, bill 2 r s v := by
  obtain ⟨t,ht⟩ := h s hs
  have sp : Spaced (T.image (form s)) (intercept 2 r s) := by
    apply line_space _ (a:=t)
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact ht v hv
  have low := moment_one sp
  rw [card_image_of_injOn inj,sum_image inj] at low
  simp only [bill,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [low]

lemma axis_bound {g : Point → ℕ} (cap : CapTwo T g) (bound : ∀ v ∈ T, g v < r) :
    96*(∑ v ∈ T, (centered 2 r (g v))^2) ≤ 4*((r:ℝ)^3-r) := by
  have cost := sum_limited cap (range r) (fun v hv => mem_range.mpr (bound v hv))
    (fun i => (centered 2 r i)^2) (fun _ => sq_nonneg _)
  have f : (∑ i ∈ range r, (centered 2 r i)^2) = ((r:ℝ)^3-r)/48 := by
    unfold centered
    simp only [div_pow]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [full_square_sum]
    push_cast
    ring
  rw [f] at cost
  linarith only [cost]

structure DoubleSquare (r : ℕ) (A B : Board) : Prop where
  disj : Disjoint A B
  four : Four r (A ∪ B)
  colA : Uniform A
  colB : Uniform B
  sum : Set.InjOn (form (-1)) A
  diff : Set.InjOn (form 1) B
  smallA : A.card ≤ r
  smallB : B.card ≤ r

lemma DoubleSquare.energy (g : DoubleSquare r A B) :
    5*(A.card:ℝ)^3+4*(B.card:ℝ)^3+(∑ v ∈ B, bill 2 r (-1) v)
      ≤ 8*(r:ℝ)^3+8*r := by
  have x := axis_bound g.four.column g.four.left
  have y := axis_bound g.four.row g.four.right
  have z := both_bills 2 r (A ∪ B)
  rw [sum_union g.disj,sum_union g.disj,card_union_of_disjoint g.disj,Nat.cast_add] at z
  have sa := single_moment r (-1) (Or.inr rfl) g.colA g.sum
  have db := single_moment r 1 (Or.inl rfl) g.colB g.diff
  obtain ⟨t,ht⟩ := g.colA 1 (Or.inl rfl)
  have da := line_moment r 1 t (g.four.diff.subset subset_union_left) ht
  have ka : (A.card:ℝ) ≤ r := by exact_mod_cast g.smallA
  have kb : (B.card:ℝ) ≤ r := by exact_mod_cast g.smallB
  linarith only [x,y,z,sa,db,da,ka,kb]

theorem DoubleSquare.basic (g : DoubleSquare r A B) :
    5*(A.card:ℝ)^3+5*(B.card:ℝ)^3 ≤ 8*(r:ℝ)^3+8*r := by
  obtain ⟨t,ht⟩ := g.colB (-1) (Or.inr rfl)
  have sb := line_moment r (-1) t (g.four.add.subset subset_union_right) ht
  linarith only [g.energy,sb]

theorem DoubleSquare.extra (g : DoubleSquare r A B) (inj : Set.InjOn (form (-1)) B) :
    5*(A.card:ℝ)^3+8*(B.card:ℝ)^3 ≤ 8*(r:ℝ)^3+8*r := by
  have sb := single_moment r (-1) (Or.inr rfl) g.colB inj
  linarith only [g.energy,sb]

end ArcLift.Repeated
