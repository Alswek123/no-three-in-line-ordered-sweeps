import GridProblem
import InfoLoss
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
open Finset
noncomputable section
namespace Reveal

variable {n : ℕ} {T : Finset (Site n)} {A : Finset (Finset (Site n))}

def row (T : Finset (Site n)) (i : Fin n) := T.filter fun x => x.1 = i
def columns (T : Finset (Site n)) (i : Fin n) := (row T i).image Prod.snd

theorem two_ub (h : legalSet T) (i : Fin n) : (row T i).card ≤ 2 := by
  by_contra! he
  obtain ⟨r,hr,x,hx,y,hy,rx,ry,xy⟩ := two_lt_card.mp he
  obtain ⟨rt,ri⟩ := mem_filter.mp hr
  obtain ⟨xt,xi⟩ := mem_filter.mp hx
  obtain ⟨yt,yi⟩ := mem_filter.mp hy
  exact h r rt x xt y yt rx ry xy (by simp [ri,xi,yi])

theorem row_exact (h : legalSet T) (ht : T.card = 2*n) (i : Fin n) :
    (columns T i).card = 2 := by
  have e : ∑ j : Fin n, (row T j).card = 2*n := by
    simpa [row,ht] using sum_card_fiberwise_eq_card_filter T univ Prod.fst
  have hb := two_ub h
  have g : (row T i).card = 2 := by
    apply le_antisymm (hb i)
    by_contra! hbad
    have a := sum_lt_sum (s := univ) (g := fun _ => 2)
      (fun j _ => hb j) ⟨i,mem_univ _,hbad⟩
    rw [e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm n] at a
    exact lt_irrefl _ a
  unfold columns
  rw [card_image_of_injOn, g]
  intro x hx y hy e
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e

theorem at_column {i j : Fin n} : j ∈ columns T i ↔ (i,j) ∈ T := by
  rw [columns,mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,h,e⟩
    obtain ⟨hm,hx⟩ := mem_filter.mp h
    change y = j at e
    change x = i at hx
    subst x; subst y
    exact hm
  · exact fun h => ⟨(i,j),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem row_count (h : ∀ T ∈ A, T.card = 2*n ∧ legalSet T) :
    A.card ≤ (n.choose 2)^n := by
  let C := powersetCard 2 (univ : Finset (Fin n))
  let f : ↥A → Fin n → ↥C := fun T i => ⟨columns T.val i,
    mem_powersetCard.mpr ⟨subset_univ _,row_exact (h _ T.property).2 (h _ T.property).1 i⟩⟩
  have hf : Function.Injective f := by
    intro U V e
    apply Subtype.ext
    ext x
    obtain ⟨i,j⟩ := x
    have he : columns U.val i = columns V.val i := congrArg Subtype.val (congrFun e i)
    rw [← at_column, ← at_column,he]
  have a := Fintype.card_le_of_injective f hf
  simpa only [C,Fintype.card_coe,Fintype.card_fun,card_powersetCard,card_univ,
    Fintype.card_fin] using a

theorem log_two : (3:ℝ)/5 ≤ Real.log 2 := by
  have h := Real.log_le_log (show (0:ℝ) < (5/4)^3 by norm_num)
    (show ((5:ℝ)/4)^3 ≤ 2 by norm_num)
  rw [Real.log_pow] at h
  have h1 := log_tangent (show 0 < (5:ℝ)/4 by norm_num) (show (0:ℝ) < 1 by norm_num)
  rw [Real.log_one] at h1
  norm_num at h
  linarith

theorem short_board (hn : 0 < n) (hs : Real.log n ≤ 5500) (ha : A.Nonempty)
    (h : ∀ T ∈ A, T.card = 2*n ∧ legalSet T) :
    Real.log (A.card:ℝ) ≤ ((2:ℝ)-1/10000)*n*Real.log n := by
  have a : (A.card:ℝ) ≤ ((n:ℝ)^2 / 2)^n := by
    have e : 2 * (n.choose 2) ≤ n^2 := by
      rw [Nat.choose_two_right,sq]
      exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have b : (n.choose 2:ℝ) ≤ (n:ℝ)^2 / 2 := by
      rw [le_div_iff₀ (by norm_num),mul_comm]
      exact_mod_cast e
    exact (Nat.cast_le.mpr (row_count h)).trans
      (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) b _)
  have c := Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ha)) a
  rw [Real.log_pow, Real.log_div (by positivity) (by norm_num), Real.log_pow] at c
  push_cast at c
  have np : 0 ≤ (n:ℝ) := by positivity
  linarith only [c,mul_le_mul_of_nonneg_left hs np,mul_le_mul_of_nonneg_left log_two np,np]

end Reveal
