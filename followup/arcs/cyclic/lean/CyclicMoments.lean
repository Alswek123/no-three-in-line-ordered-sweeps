import CyclicArc

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


variable {I F A : Type*} [Field F] [Fintype F] [Fintype I]

/-- The number of equal projected pairs with order and including the diagonal. -/
def energy (v : I → A) : ℤ :=
  ∑ i, ∑ j, if v i = v j then (1:ℤ) else 0

/-- Ordered pairs, off the diagonal. -/
def collisions (v : I → A) : ℤ := energy v - Fintype.card I

theorem coll_eq (v : I → A) :
    collisions v = ∑ i, ∑ j, if i ≠ j ∧ v i = v j then (1:ℤ) else 0 := by
  have h (i j : I) : (if v i = v j then (1:ℤ) else 0) =
      (if i ≠ j ∧ v i = v j then 1 else 0) + (if i = j then 1 else 0) := by
    by_cases e : i = j
    · simp [e]
    simp [e]
  unfold collisions energy
  simp_rw [h, sum_add_distrib]
  simp

theorem coll_nonneg (v : I → A) : 0 ≤ collisions v := by
  rw [coll_eq]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> decide

def mark (l : AffLine F) (x : F × F) : ℤ :=
  if intercept l.1 x = l.2 then 1 else 0

def weight (v : I → F × F) (l : AffLine F) : ℤ :=
  (affThrough v l).card

omit [Fintype F] in
theorem weight_eq (v : I → F × F) (l : AffLine F) :
    weight v l = ∑ i, mark l (v i) := by
  simp only [mark,weight,affThrough,sum_boole]

theorem mark_pencil (x : F × F) :
    ∑ l : AffLine F, mark l x = (Fintype.card F : ℤ)+1 := by
  rw [Fintype.sum_prod_type]
  simp [mark,Fintype.card_option]

theorem mark_pair (x y : F × F) :
    ∑ l : AffLine F, mark l x * mark l y =
      1 + Fintype.card F * (if x=y then (1:ℤ) else 0) := by
  by_cases h : x = y
  · subst y
    have z (l : AffLine F) : mark l x * mark l x = mark l x := by
      unfold mark
      split <;> decide
    simp_rw [z]
    rw [mark_pencil,if_pos trivial]
    ring
  rw [if_neg h,mul_zero,add_zero,Fintype.sum_prod_type]
  have z (d : Option F) :
      ∑ b, mark (d,b) x * mark (d,b) y =
        if d = Oval.dir x y then (1:ℤ) else 0 := by
    rw [sum_eq_single_of_mem (intercept d x) (mem_univ _)]
    · by_cases e : d = Oval.dir x y
      · subst d
        simp [mark,Oval.dir_spec x y]
      · have t : intercept d y ≠ intercept d x := fun t => e (Oval.dir_unique h d t.symm)
        simp [mark,e,t]
    intro b _ hb
    simp [mark,Ne.symm hb]
  simp_rw [z]
  simp

theorem first_moment (v : I → F × F) :
    ∑ l, weight v l = (Fintype.card F + 1 : ℤ)* Fintype.card I := by
  simp_rw [weight_eq]
  rw [sum_comm]
  simp only [mark_pencil,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem second_moment (v : I → F × F) :
    ∑ l, weight v l ^ 2 =
      (Fintype.card I : ℤ)^2 + Fintype.card F * energy v := by
  simp_rw [weight_eq,pow_two,sum_mul_sum]
  rw [sum_comm]
  conv_lhs => enter [2,i]; rw [sum_comm]
  simp_rw [mark_pair,sum_add_distrib,← mul_sum]
  simp only [sum_const,card_univ,nsmul_eq_mul,energy]
  ring


def deviation (r m : ℤ) := (m-r)*(m-r-1)

theorem dev_nonneg (r m : ℤ) : 0 ≤ deviation r m := by
  unfold deviation
  by_cases h : m ≤ r
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact mul_nonneg (by omega) (by omega)

theorem sum_dev (v : I → F × F) (r : ℤ)
    (size : (Fintype.card I : ℤ) = r * Fintype.card F) :
    ∑ l, deviation r (weight v l) =
      r * Fintype.card F * ((Fintype.card F : ℤ)-r) + Fintype.card F * collisions v := by
  have k (m : ℤ) : deviation r m = m^2 - (2*r+1)*m + (r^2+r) := by
    unfold deviation
    ring
  simp_rw [k]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,second_moment,first_moment,
    sum_const,card_univ,Fintype.card_prod,Fintype.card_option,nsmul_eq_mul]
  unfold collisions
  push_cast
  rw [size]
  ring

theorem inj_of_coll_zero {v : I → A} (h : collisions v = 0) : Function.Injective v := by
  intro i j e
  by_contra ij
  rw [coll_eq] at h
  have n (i j : I) : (0:ℤ) ≤ if i ≠ j ∧ v i = v j then 1 else 0 := by
    split <;> decide
  have z := single_le_sum (f:=fun a => ∑ b,
    if a ≠ b ∧ v a = v b then (1:ℤ) else 0)
      (fun a _ => sum_nonneg fun b _ => n a b) (mem_univ i)
  have t := single_le_sum (f:=fun b =>
    if i ≠ b ∧ v i = v b then (1:ℤ) else 0)
      (fun b _ => n i b) (mem_univ j)
  rw [h] at z
  have b := t.trans z
  simp [ij,e] at b

end CyclicTriples
