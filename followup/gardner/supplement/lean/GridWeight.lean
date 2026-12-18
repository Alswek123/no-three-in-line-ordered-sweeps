import GridCover
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! ## Basis -/

namespace Fifths
open Finset
noncomputable section

abbrev Tag := ℤ × ℤ
abbrev Expo := ℕ × ℕ
abbrev Code := Tag × Expo

def deg (e : Expo) : ℕ := e.1 + e.2
def mono (e : Expo) (x : Site) := x 0 ^ e.1 * x 1 ^ e.2

def entry (d : ℕ) (a : Code) (x : Site) :=
  if res d x = a.1 then mono a.2 (reduce d x) else 0

variable {I : Type} [Fintype I] [DecidableEq I] {d p : ℕ} {z : I → Site}

def mat (z : I → Site) (d : ℕ) (a : I → Code) : Matrix I I ℤ :=
  Matrix.of fun i j => entry d (a i) (z j)

def wt (a : I → Code) := ∑ i, deg (a i).2

def costs (z : I → Site) (d : ℕ) := {n : ℕ | ∃ a, (mat z d a).det ≠ 0 ∧ wt a = n}

def weight (z : I → Site) (d : ℕ) := sInf (costs z d)

def Full (z : I → Site) (d : ℕ) := (costs z d).Nonempty

lemma Full.min (h : Full z d) : ∃ a, (mat z d a).det ≠ 0 ∧ wt a = weight z d :=
  Nat.sInf_mem h

lemma weight_le {a : I → Code} (h : (mat z d a).det ≠ 0) : weight z d ≤ wt a :=
  Nat.sInf_le (s:=costs z d) ⟨a,h,rfl⟩

lemma matching {a : I → Code} (h : (mat z d a).det ≠ 0) :
    ∃ σ : Equiv.Perm I, ∀ j, (a (σ j)).1 = res d (z j) := by
  rw [Matrix.det_apply'] at h
  obtain ⟨σ,_,u⟩ := exists_ne_zero_of_sum_ne_zero h
  have v := prod_ne_zero_iff.mp (right_ne_zero_of_mul u)
  refine ⟨σ,fun j => ?_⟩
  have := v j (mem_univ _)
  by_contra e
  exact this (if_neg (Ne.symm e))

lemma codes_inj {a : I → Code} (h : (mat z d a).det ≠ 0) : Function.Injective a := by
  intro i j e
  by_contra n
  exact h (Matrix.det_zero_of_row_eq n (funext fun k => by simp [mat,e]))

lemma det_rows_sum {α : Type} (A : I → Finset α) (g : I → α → I → ℤ) :
    (Matrix.of fun i j => ∑ t ∈ A i, g i t j).det =
      ∑ a ∈ Fintype.piFinset A, (Matrix.of fun i j => g i (a i) j).det := by
  have e := (Matrix.detRowAlternating (n:=I) (R:=ℤ)).toMultilinearMap.map_sum_finset
    (α:=fun _ => α) g A
  simp only [← sum_apply]
  exact e

end
end Fifths

/-! ## Expand -/

namespace Fifths
open Finset
noncomputable section

def rect (e : Expo) := range (e.1+1) ×ˢ range (e.2+1)
def coef (a : ℤ) (n i : ℕ) : ℤ := a^(n-i)*(n.choose i:ℤ)
def shiftCoef (d : ℕ) (r : Tag) (e f : Expo) :=
  coef (r.1/d) e.1 f.1 * coef (r.2/d) e.2 f.2

variable {d p : ℕ}

lemma split_coord (a : ℤ) (hd : 0 < d) (p : ℕ) :
    a / d = p * (a / (↑(d*p:ℕ):ℤ)) + (a % ↑(d*p:ℕ)) / d := by
  calc
    _ = (a % (↑(d*p:ℕ):ℤ) + ↑(d*p:ℕ)*(a / ↑(d*p:ℕ))) / d := by rw [Int.emod_add_ediv]
    _ = _ := by
      rw [Nat.cast_mul,mul_assoc,Int.add_mul_ediv_left _ _ (by omega : (d:ℤ) ≠ 0),add_comm]

lemma expand_mono (x : Site) (hd : 0 < d) (p : ℕ) (e : Expo) :
    mono e (reduce d x) =
      ∑ f ∈ rect e, (p:ℤ)^deg f * shiftCoef d (res (d*p) x) e f *
        mono f (reduce (d*p) x) := by
  unfold mono reduce rect
  rw [split_coord (x 0) hd p,split_coord (x 1) hd p,add_pow,add_pow,sum_mul,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [deg,shiftCoef,coef,res,pow_add,mul_pow]
  ring

def lowerTag (d : ℕ) (r : Tag) : Tag := (r.1 % d,r.2 % d)
def factor (d : ℕ) (a b : Code) :=
  if lowerTag d b.1 = a.1 then shiftCoef d b.1 a.2 b.2 else 0

lemma lowerTag_res (x : Site) (d p : ℕ) :
    lowerTag d (res (d*p) x) = res d x := by
  have t : (d:ℤ) ∣ (↑(d*p:ℕ):ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_right ..
  simp only [lowerTag,res,Int.emod_emod_of_dvd _ t]

lemma expand_entry (x : Site) (hd : 0 < d) (p : ℕ) (a : Code)
    (s : Finset Tag) (h : res (d*p) x ∈ s) :
    entry d a x =
      ∑ b ∈ s ×ˢ rect a.2, ((p:ℤ)^deg b.2 * factor d a b) * entry (d*p) b x := by
  rw [sum_product,sum_eq_single_of_mem _ h]
  · by_cases e : res d x = a.1
    · simp only [entry,factor,lowerTag_res,e,if_true]
      exact expand_mono x hd p a.2
    · simp [entry,factor,lowerTag_res,e]
  · intro r _ n
    simp [entry,Ne.symm n]

end
end Fifths

/-! ## Step -/

namespace Fifths
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {d p : ℕ} {z : I → Site} {a : I → Code}

def choices (z : I → Site) (d p : ℕ) (a : I → Code) :=
  Fintype.piFinset (fun i => (univ.image fun j => res (d*p) (z j)) ×ˢ rect (a i).2)

lemma expand_det (z : I → Site) (hd : 0 < d) (p : ℕ) (a : I → Code) :
    (mat z d a).det = ∑ b ∈ choices z d p a,
      ((p:ℤ) ^ wt b * ∏ i, factor d (a i) (b i)) * (mat z (d*p) b).det := by
  let s := univ.image fun j => res (d*p) (z j)
  let g (i : I) (b : Code) (j : I) :=
    ((p:ℤ)^deg b.2 * factor d (a i) b) * entry (d*p) b (z j)
  have e : mat z d a = Matrix.of fun i j => ∑ b ∈ s ×ˢ rect (a i).2, g i b j := by
    ext i j
    exact expand_entry _ hd p _ _ (mem_image_of_mem _ (mem_univ j))
  rw [e,det_rows_sum]
  refine sum_congr rfl fun b _ => ?_
  let v (i : I) := (p:ℤ)^deg (b i).2 * factor d (a i) (b i)
  rw [show (Matrix.of fun i j => g i (b i) j) =
      Matrix.of fun i j => v i * mat z (d*p) b i j from rfl,Matrix.det_mul_column]
  simp only [v,prod_mul_distrib,prod_pow_eq_pow_sum,wt]

lemma det_weight_dvd (hd : 0 < d) (p : ℕ) (a : I → Code) :
    (p:ℤ)^weight z (d*p) ∣ (mat z d a).det := by
  rw [expand_det _ hd p]
  apply dvd_sum
  intro b _
  by_cases e : (mat z (d*p) b).det = 0
  · simp [e]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (weight_le e)) _) _

lemma wt_refine {b : I → Code} (h : b ∈ choices z d p a) : wt b ≤ wt a := by
  refine sum_le_sum fun i _ => ?_
  have e := (mem_product.mp (Fintype.mem_piFinset.mp h i)).2
  obtain ⟨c,f⟩ := mem_product.mp e
  exact Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp c)) (Nat.le_of_lt_succ (mem_range.mp f))

lemma refine_weight (h : Full z d) (hd : 0 < d) (p : ℕ) :
    Full z (d*p) ∧ weight z (d*p) ≤ weight z d := by
  obtain ⟨a,ha,e⟩ := h.min
  rw [expand_det _ hd p] at ha
  obtain ⟨b,hb,t⟩ := exists_ne_zero_of_sum_ne_zero ha
  have u := right_ne_zero_of_mul t
  exact ⟨⟨_,b,u,rfl⟩,(weight_le u).trans ((wt_refine hb).trans e.le)⟩

end
end Fifths

/-! ## Mass -/

namespace Fifths
open Finset
noncomputable section

lemma expo_count {I : Type} (s : Finset I) (f : I → Expo) (h : Set.InjOn f s) :
    mass s.card ≤ 4 * ∑ i ∈ s, deg (f i) := by
  classical
  unfold mass
  split
  next a =>
    let n := Nat.sqrt s.card
    let r := (n+1)/2
    have v : 2*r^2 ≤ s.card := by
      have q : n^2 ≤ s.card := by rw [sq]; exact Nat.sqrt_le _
      have e : 2*r ≤ n+1 := Nat.div_mul_le_self _ _ |>.trans' (by rw [mul_comm])
      by_cases c : n ≤ 2
      · have : r ≤ 1 := by omega
        exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)) a
      have g : (n+1)^2 ≤ 2*n^2 := by nlinarith
      nlinarith only [g,q,Nat.pow_le_pow_left e 2]
    have u : n ≤ 2*r := by unfold r; omega
    let t := s.filter fun i => deg (f i) < r
    have b : t.card ≤ r^2 := by
      have e : t.card ≤ (range r ×ˢ range r).card := by
        apply card_le_card_of_injOn f
        · intro i hi
          have c := (mem_filter.mp hi).2
          unfold deg at c
          exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
        · exact h.mono (filter_subset _ _)
      simpa [sq] using e
    have w : (s \ t).card * r ≤ ∑ i ∈ s, deg (f i) := by
      calc
        _ = ∑ _ ∈ s \ t, r := by simp
        _ ≤ ∑ i ∈ s \ t, deg (f i) := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
          exact le_of_not_gt fun e => hj (mem_filter.mpr ⟨hi,e⟩)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
    have k : s.card ≤ 2*(s \ t).card := by have := card_sdiff_add_card_eq_card (show t ⊆ s from filter_subset ..); omega
    change s.card*n ≤ _
    linarith only [w,Nat.mul_le_mul k u]
  next => exact Nat.zero_le _

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} {z : I → Site} {a : I → Code}

def block (z : I → Site) (d : ℕ) (r : Tag) := part univ (fun j => res d (z j)) r

def blockCost (z : I → Site) (d : ℕ) :=
  ∑ r ∈ univ.image (fun i => res d (z i)), mass (block z d r).card

lemma mass_bound (h : (mat z d a).det ≠ 0) : blockCost z d ≤ 4 * wt a := by
  obtain ⟨σ,e⟩ := matching h
  let f (i : I) := (a (σ i)).2
  have t : wt a = ∑ i, deg (f i) := (Equiv.sum_comp σ (fun i => deg (a i).2)).symm
  rw [t,← sum_part univ (fun i => res d (z i)),mul_sum]
  refine sum_le_sum fun r _ => expo_count _ _ ?_
  intro i hi j hj v
  apply σ.injective
  apply codes_inj h
  exact Prod.ext ((e i).trans (((mem_part.mp hi).2.trans (mem_part.mp hj).2.symm).trans
    (e j).symm)) v

end
end Fifths

/-! ## Link -/

namespace Fifths
open Finset

def sites (S : Finset Site) (i : S) : Site := i.val

lemma block_sites (S : Finset Site) (d : ℕ) (r : Tag) :
    (block (sites S) d r).card = (part S (res d) r).card := by
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · exact fun i hi => mem_part.mpr ⟨i.property,(mem_part.mp hi).2⟩
  · exact fun i _ j _ => Subtype.ext
  · intro x hx
    obtain ⟨h,e⟩ := mem_part.mp hx
    exact ⟨⟨x,h⟩,mem_part.mpr ⟨mem_univ _,e⟩,rfl⟩

lemma cost_sites (S : Finset Site) (d : ℕ) :
    cost S (res d) = blockCost (sites S) d := by
  have e : S.image (res d) = univ.image (fun i => res d (sites S i)) := by
    ext r
    constructor
    · intro hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩
    · intro hr
      obtain ⟨i,_,rfl⟩ := mem_image.mp hr
      exact mem_image_of_mem _ i.property
  simp only [cost,e,blockCost,block_sites]

end Fifths

/-! ## Norm -/

namespace Fifths
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {d N : ℕ} {z : I → Site} {a : I → Code}

lemma natAbs_sum {α : Type} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma natAbs_prod {α : Type} (s : Finset α) (f : α → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [prod_insert h,prod_insert h,Int.natAbs_mul,ih]

lemma det_row_bound (A : Matrix I I ℤ) :
    A.det.natAbs ≤ ∏ i, ∑ j, (A i j).natAbs := by
  rw [← Matrix.det_transpose,Matrix.det_apply,Fintype.prod_sum]
  apply (natAbs_sum _ _).trans
  let F (σ : I → I) := ∏ i, (A i (σ i)).natAbs
  let f (σ : Equiv.Perm I) : I → I := σ
  calc
    _ = ∑ σ : Equiv.Perm I, F (f σ) := by
      refine sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with t|t <;>
        simp [t,F,f,natAbs_prod]
    _ = ∑ σ ∈ univ.image f, F σ := (sum_image (fun _ _ _ _ e => Equiv.ext (congrFun e))).symm
    _ ≤ ∑ σ, F σ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)

lemma block_charge (h : (mat z d a).det ≠ 0) :
    ∑ i, localMass (block z d (a i).1).card = blockCost z d := by
  obtain ⟨σ,e⟩ := matching h
  rw [← Equiv.sum_comp σ (fun i => localMass (block z d (a i).1).card)]
  simp only [e]
  rw [← sum_part univ (fun i => res d (z i))]
  refine sum_congr rfl fun r _ => ?_
  rw [show (∑ i ∈ part univ (fun i => res d (z i)) r,
        localMass (block z d (res d (z i))).card) =
      ∑ _ ∈ block z d r, localMass (block z d r).card from
      sum_congr rfl fun i hi => by rw [(mem_part.mp hi).2]]
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,localMass,mass]
  split <;> simp

omit [DecidableEq I] in
lemma row_bound (hd : 0 < d) (hn : 1 ≤ N) (u : ∀ i, z i ∈ board N)
    (b : Fintype.card I ≤ N^2) (a : Code) :
    ∑ j, (entry d a (z j)).natAbs ≤ N^(deg a.2 + 2 * localMass (block z d a.1).card) := by
  have e : (block z d a.1).card ≤ N^(2 * localMass (block z d a.1).card) := by
    unfold localMass
    split
    next t =>
      have q : 1 ≤ Nat.sqrt (block z d a.1).card := Nat.le_sqrt.mpr (by omega)
      exact (card_le_univ _).trans (b.trans (Nat.pow_le_pow_right hn (by omega)))
    next => simp; omega
  have f (j : I) (i : Fin 2) : (reduce d (z j) i).natAbs ≤ N := by
    obtain ⟨a,c⟩ := mem_board.mp (u j) i
    have n := Int.ediv_nonneg a (show 0 ≤ (d:ℤ) by omega)
    have l := Int.ediv_le_self (d:ℤ) a
    unfold reduce
    omega
  calc
    _ = ∑ j ∈ block z d a.1, (mono a.2 (reduce d (z j))).natAbs := by
      simp only [block,part,sum_filter,entry,apply_ite Int.natAbs,Int.natAbs_zero]
    _ ≤ ∑ _ ∈ block z d a.1, N^deg a.2 := by
      apply sum_le_sum
      intro j _
      rw [mono,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,deg,pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (f j _) _) (Nat.pow_le_pow_left (f j _) _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,pow_add,mul_comm]
      exact Nat.mul_le_mul_left _ e

theorem det_size (hd : 0 < d) (hn : 1 ≤ N) (u : ∀ i, z i ∈ board N)
    (b : Fintype.card I ≤ N^2) (h : (mat z d a).det ≠ 0) :
    (mat z d a).det.natAbs ≤ N^(9 * wt a) := by
  apply (det_row_bound _).trans
  apply le_trans (prod_le_prod' (s:=univ) fun i _ => row_bound hd hn u b (a i))
  rw [prod_pow_eq_pow_sum,sum_add_distrib,← mul_sum,block_charge h]
  exact Nat.pow_le_pow_right hn (by change wt a + _ ≤ _; linarith only [mass_bound h])

end
end Fifths
