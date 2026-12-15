import SmallSides
import StripeCap
namespace Rectangle
open Finset Board
noncomputable section

lemma extra01 (r : ℕ) (i : ℤ) : extra r i ≤ 1 := by
  unfold extra
  split <;> decide

variable {q p r : ℕ} {e : ℤ} {S : Finset Pt}

lemma Setup.regular (h : Setup q p r e S) (o : Root) (hq : 2 ≤ q)
    (ex : ¬(q=4 ∨ q=5)) :
    (S.card:ℝ) ≤ ((blocks p S).card:ℝ)*((q:ℝ)*alpha o-loss q)+alpha o*r := by
  have a := alpha_range o
  have t : (q:ℝ)+1 ≤ (q:ℝ)*alpha o-loss q := by
    have q2 : 2 ≤ (q:ℝ) := by exact_mod_cast hq
    have t := mul_le_mul_of_nonneg_left (show (1.57:ℝ) ≤ alpha o by linarith)
      (by positivity : (0:ℝ) ≤ q)
    linarith only [q2,t,loss_le q]
  have v := h.charge (c:=alpha o/2) t (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by linarith)
  rw [show 2*(alpha o/2) = alpha o by ring] at v
  apply v
  intro b _
  unfold wt
  rw [← local_card]
  exact mixed_gap o (by omega) (side01 b e) ex (extra01 _ _) (extra01 _ _)
    (h.fit b) (inherited p b h.cap)

lemma side_one {u v : ℕ} (_hu : u ≤ 1) (hv : v ≤ 1)
    (b : inside (1+u) (1+v) e S) : S.card ≤ 1+u := by
  have aux : S.card ≤ (Ico (0:ℤ) (↑(1+u):ℤ)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      have r := b _ ha
      exact mem_Ico.mpr ⟨r.1,r.2.1⟩
    · intro i hi j hj eq
      have m := b i hi
      have n := b j hj
      exact Prod.ext eq (by omega)
  rwa [Int.card_Ico,sub_zero,Int.toNat_natCast] at aux

lemma Setup.one (h : Setup 1 p r e S) :
    (S.card:ℝ) ≤ ((blocks p S).card:ℝ)*2 ∧
    (S.card:ℝ) ≤ ((blocks p S).card:ℝ)+2*r := by
  let U := blocks p S
  have sm (b : Pt) : wt p S b ≤ 1+(extra r b.1:ℝ) := by
    unfold wt
    rw [← local_card]
    exact_mod_cast side_one (extra01 _ _) (extra01 _ _) (h.fit b)
  rw [← total_wt p]
  have tw (b : Pt) (_ : b ∈ U) : wt p S b ≤ 2 := by
    linarith only [sm b,extra_le r b.1]
  constructor
  · simpa only [nsmul_eq_mul] using sum_le_card_nsmul U _ _ tw
  suffices t : (∑ b ∈ U, (wt p S b - 1)) ≤ 2*(r:ℝ) by
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at t
    exact (sub_le_iff_le_add'.mp t)
  unfold U
  rw [← sum_fiberwise_of_maps_to h.stripes.1.1,← extra_sum h.small.le,mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases x : extra r i = 0
  · rw [x,Nat.cast_zero,mul_zero]
    apply sum_nonpos
    intro b hb
    have m := sm b
    rw [(mem_filter.mp hb).2,x,Nat.cast_zero,add_zero] at m
    exact sub_nonpos.mpr m
  have y : extra r i = 1 := by have := extra01 r i; omega
  let V := U.filter (fun b => b.1=i)
  calc
    _ ≤ ∑ b ∈ V, wt p S b/2 := by
      apply sum_le_sum
      intro b hb
      linarith only [tw b (mem_filter.mp hb).1]
    _ ≤ 2*(extra r i:ℝ) := by
      rw [← Finset.sum_div]
      have a : (∑ b ∈ V, wt p S b) ≤ 2*((1:ℕ)+(extra r i:ℝ)) := h.stripes.1.2 i hi
      rw [y] at a ⊢
      push_cast at a ⊢
      linarith only [a]

#print axioms Setup.regular
#print axioms Setup.one
end
end Rectangle
