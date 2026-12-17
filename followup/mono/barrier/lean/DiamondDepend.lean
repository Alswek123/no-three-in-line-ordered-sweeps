import DiamondClip

open Finset
noncomputable section
namespace Reveal
namespace Diamond

/-! Finite dependency estimates for bounded nonnegative variables.
No positive association or monotone events are assumed. -/
namespace Depend

variable {E Ω : Type} [Fintype Ω]

structure Model (E Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  x : E → Ω → ℝ
  nbr : E → Finset E
  t : ℝ
  pn : ∀ w, 0 ≤ p w
  total : ∑ w, p w = 1
  xn : ∀ i w, 0 ≤ x i w
  xu : ∀ i w, x i w ≤ 1
  tn : 0 ≤ t
  tu : t ≤ 1

namespace Model
variable (D : Model E Ω)

def expct (f : Ω → ℝ) := ∑ w, D.p w * f w
def μ (i : E) := D.expct (D.x i)
def pair (i j : E) := D.expct (fun w => D.x i w * D.x j w)
def prodF (A : Finset E) (w : Ω) := ∏ i ∈ A, (1-D.t*D.x i w)
def Z (A : Finset E) := D.expct (D.prodF A)
def hit (i : E) (A : Finset E) := D.expct (fun w => D.x i w * D.prodF A w)
def both (i j : E) (A : Finset E) :=
  D.expct (fun w => D.x i w * D.x j w * D.prodF A w)
def budget (A : Finset E) := ∑ i ∈ A, D.μ i

structure Good : Prop where
  one : ∀ i A, Disjoint A (D.nbr i) → D.hit i A = D.μ i * D.Z A
  two : ∀ i j A, Disjoint A (D.nbr i) → Disjoint A (D.nbr j) →
    D.both i j A = D.pair i j * D.Z A
  cap : ∀ i, 4*D.t*D.budget (D.nbr i) ≤ 1

theorem mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : D.expct f ≤ D.expct g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (D.pn w)

theorem pos {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ D.expct f :=
  sum_nonneg fun w _ => mul_nonneg (D.pn w) (h w)

theorem μ_pos (i : E) : 0 ≤ D.μ i := D.pos (D.xn i)
theorem pair_pos (i j : E) : 0 ≤ D.pair i j :=
  D.pos fun w => mul_nonneg (D.xn i w) (D.xn j w)

theorem small (i : E) (w : Ω) : 0 ≤ 1-D.t*D.x i w := by
  have := mul_le_mul_of_nonneg_left (D.xu i w) D.tn
  linarith [D.tu]

theorem prod_pos (A : Finset E) (w : Ω) : 0 ≤ D.prodF A w :=
  prod_nonneg fun i _ => D.small i w

theorem z_pos (A : Finset E) : 0 ≤ D.Z A := D.pos (D.prod_pos A)

theorem budget_mono {A B : Finset E} (h : A ⊆ B) : D.budget A ≤ D.budget B :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => D.μ_pos i

theorem prod_le_one (A : Finset E) (w : Ω) : D.prodF A w ≤ 1 :=
  Finset.prod_le_one (fun i _ => D.small i w)
    (fun i _ => sub_le_self _ (mul_nonneg D.tn (D.xn i w)))

theorem prod_anti [DecidableEq E] {A B : Finset E} (h : A ⊆ B) (w : Ω) :
    D.prodF B w ≤ D.prodF A w := by
  have l := mul_le_of_le_one_left (D.prod_pos A w) (D.prod_le_one (B \ A) w)
  unfold prodF at *
  rwa [prod_sdiff h] at l

theorem z_anti {A B : Finset E} (h : A ⊆ B) : D.Z B ≤ D.Z A :=
  by classical exact D.mono (D.prod_anti h)

theorem hit_anti (i : E) {A B : Finset E} (h : A ⊆ B) :
    D.hit i B ≤ D.hit i A :=
  by classical exact D.mono fun w => mul_le_mul_of_nonneg_left (D.prod_anti h w) (D.xn i w)

theorem both_anti (i j : E) {A B : Finset E} (h : A ⊆ B) :
    D.both i j B ≤ D.both i j A :=
  by
    classical
    exact D.mono fun w => mul_le_mul_of_nonneg_left (D.prod_anti h w)
      (mul_nonneg (D.xn i w) (D.xn j w))

theorem split [DecidableEq E] {i : E} {A : Finset E} (h : i ∉ A) :
    D.Z (insert i A) = D.Z A - D.t * D.hit i A := by
  unfold Z hit expct prodF
  simp only [prod_insert h,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  ring

theorem product_linear [DecidableEq E] (A : Finset E) (w : Ω) :
    1-D.t*(∑ i ∈ A, D.x i w) ≤ D.prodF A w := by
  induction A using Finset.induction_on with
  | empty => simp [prodF]
  | @insert i a hi ih =>
    have h := mul_le_mul_of_nonneg_left (D.prod_le_one a w)
      (mul_nonneg D.tn (D.xn i w))
    rw [sum_insert hi]
    unfold prodF at *
    rw [prod_insert hi]
    linarith

end Model
end Depend

end Diamond
end Reveal
