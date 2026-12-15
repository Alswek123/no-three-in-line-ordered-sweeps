import RectangleGap

/-! A two-way charge for repeated residues. The block weight z may already
have a correction for exceptional blocks. No injectivity of the projections
of the block set is required. -/
namespace Rectangle
open Finset
noncomputable section

def extra (r : ℕ) (i : ℤ) : ℕ := if i < r then 1 else 0

lemma extra_sum {p r : ℕ} (hr : r ≤ p) :
    (∑ i ∈ Ico (0:ℤ) p, (extra r i:ℝ)) = (r:ℝ) := by
  have h : (Ico (0:ℤ) p).filter (fun i => i < (r:ℤ)) = Ico (0:ℤ) r := by
    ext x
    simp only [mem_filter,mem_Ico]
    omega
  simp only [extra,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_boole,h]
  simp

lemma extra_le (r : ℕ) (i : ℤ) : (extra r i:ℝ) ≤ 1 := by
  unfold extra
  split <;> norm_num

variable {q p r : ℕ} {U : Finset Pt} {z : Pt → ℝ} {a c : ℝ}

def stripe (q p r : ℕ) (U : Finset Pt) (z : Pt → ℝ) (x : Pt → ℤ) : Prop :=
  (∀ b ∈ U, x b ∈ Ico (0:ℤ) p) ∧
  ∀ i ∈ Ico (0:ℤ) p, (∑ b ∈ U with x b=i, z b) ≤ 2*((q:ℝ)+extra r i)

lemma stripe.mono {x : Pt → ℤ} (h : stripe q p r U z x)
    {f : Pt → ℝ} (l : ∀ b ∈ U, f b ≤ z b) : stripe q p r U f x := by
  exact ⟨h.1,fun i hi => le_trans (sum_le_sum (fun b hb => l b (mem_filter.mp hb).1))
    (h.2 i hi)⟩

private lemma one_axis {x y : Pt → ℤ} (hr : r ≤ p)
    (aq : (q:ℝ)+1 ≤ a) (ac : c ≤ a) (hc : 0 ≤ c)
    (h : stripe q p r U z x)
    (k : ∀ b ∈ U, z b ≤ a+c*((extra r (x b):ℝ)+extra r (y b))) :
    (∑ b ∈ U, (z b - a+c*(extra r (x b):ℝ)-c*(extra r (y b):ℝ))) ≤ 2*c*r := by
  rw [← sum_fiberwise_of_maps_to h.1, ← extra_sum hr, mul_sum]
  apply sum_le_sum
  intro i hi
  let V := U.filter (fun b => x b = i)
  change (∑ b ∈ V, (z b-a+c*(extra r (x b):ℝ)-c*(extra r (y b):ℝ))) ≤ _
  have nz : 0 ≤ 2*c*(extra r i:ℝ) := by positivity
  rcases V.eq_empty_or_nonempty with h0|⟨b,hb⟩
  · rw [h0,sum_empty]
    exact nz
  have t (d : Pt) (hd : d ∈ V) : x d=i := (mem_filter.mp hd).2
  by_cases h1 : V.card = 1
  · have single : V = {b} := card_eq_one.mp h1 |>.elim fun d hd => by
      rw [hd] at hb
      rw [hd,mem_singleton.mp hb]
    rw [single,sum_singleton]
    have u := k b (mem_filter.mp hb).1
    rw [t b hb] at u ⊢
    linarith
  have two : 2 ≤ (V.card:ℝ) := by
    have m : 0 < V.card := card_pos.mpr ⟨b,hb⟩
    exact_mod_cast (show 2 ≤ V.card by omega)
  calc
    _ ≤ ∑ b ∈ V, (z b - (a-c*(extra r i:ℝ))) := by
      apply sum_le_sum
      intro d hd
      rw [t d hd]
      linarith only [show 0 ≤ c*(extra r (y d):ℝ) by positivity]
    _ ≤ 2*c*(extra r i:ℝ) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      have tmp := mul_le_mul_of_nonneg_left (extra_le r i) hc
      have w := mul_le_mul_of_nonneg_right two
        (by linarith : 0 ≤ a-c*(extra r i:ℝ))
      have l : (∑ b ∈ V, z b) ≤ 2*((q:ℝ)+extra r i) := h.2 i hi
      linarith only [w,l,aq,extra_le r i]

theorem two_axes (hr : r ≤ p) (aq : (q:ℝ)+1 ≤ a) (ac : c ≤ a) (hc : 0 ≤ c)
    (hx : stripe q p r U z Prod.fst) (hy : stripe q p r U z Prod.snd)
    (k : ∀ b ∈ U, z b ≤ a+c*((extra r b.1:ℝ)+extra r b.2)) :
    (∑ b ∈ U, z b) ≤ (U.card:ℝ)*a+2*c*r := by
  have u := one_axis (y:=Prod.snd) hr aq ac hc hx k
  have v := one_axis (y:=Prod.fst) hr aq ac hc hy (by
    intro b hb
    rw [add_comm (extra r b.2:ℝ)]
    exact k b hb)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at u v
  linarith only [u,v]

#print axioms two_axes
end
end Rectangle
