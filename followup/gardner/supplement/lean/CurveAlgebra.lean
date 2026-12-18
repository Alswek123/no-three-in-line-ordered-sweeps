import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-! ## Diff -/

namespace Curve
open MvPolynomial Finset
noncomputable section

abbrev Site := Fin 2 → ℤ
abbrev Form (R : Type) [CommSemiring R] := MvPolynomial (Fin 2) R


def Same (d : ℤ) (x y : Site) : Prop := ∀ i, d ∣ x i - y i

variable {i j : Fin 2} {p d : ℤ} {x y : Site}

lemma Same.flip (a : Same d x y) : Same d y x := fun k => dvd_sub_comm.mpr (a k)

/-- The two-variable divided differences are polynomials even at the base point. -/
lemma split_diff (ij : i ≠ j) (x : Site) (Q : Form ℤ) :
    ∃ A B : Form ℤ, eval x B = eval x (pderiv j Q) ∧
      ∀ y : Site, eval y Q - eval x Q =
        (y i - x i) * eval y A + (y j - x j) * eval y B := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨0,0,by simp,by simp⟩
  | add P Q h k =>
    obtain ⟨A,B,b,e⟩ := h
    obtain ⟨U,V,v,f⟩ := k
    refine ⟨A+U,B+V,by simp [b,v],fun y => ?_⟩
    simp only [map_add]
    linear_combination e y + f y
  | mul_X P l h =>
    obtain ⟨A,B,b,e⟩ := h
    have : l = i ∨ l = j := by omega
    rcases this with rfl | rfl
    · refine ⟨A*X l+C (eval x P),B*X l,?_,fun y => ?_⟩
      · simp [pderiv_mul,pderiv_X_of_ne ij,b]; ring
      · simp only [map_mul,map_add,eval_C,eval_X]
        linear_combination y l * e y
    · refine ⟨A*X l,B*X l+C (eval x P),?_,fun y => ?_⟩
      · simp [pderiv_mul,b]; ring
      · simp only [map_mul,map_add,eval_C,eval_X]
        linear_combination y l * e y

lemma Same.eval_diff (s : Same d y x) (Q : Form ℤ) : d ∣ eval y Q - eval x Q := by
  obtain ⟨A,B,_,e⟩ := split_diff (by decide : (0:Fin 2) ≠ 1) x Q
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left (s 0) _) (dvd_mul_of_dvd_left (s 1) _)

lemma Same.unit_at (s : Same d y x) (pd : p ∣ d) {Q : Form ℤ} (h : ¬p ∣ eval x Q) :
    ¬p ∣ eval y Q := by
  intro e
  exact h (by simpa using dvd_sub e (pd.trans (s.eval_diff Q)))

lemma eliminate (ij : i ≠ j) {F : Form ℤ} (fx : eval x F = 0)
    (smooth : ¬ p ∣ eval x (pderiv j F)) :
    ∃ B : Form ℤ, (¬p ∣ eval x B) ∧ ∀ Q : Form ℤ, ∃ R : Form ℤ,
      ∀ y : Site, eval y F = 0 →
        eval y B * (eval y Q - eval x Q) = (y i - x i) * eval y R := by
  obtain ⟨A,B,b,e⟩ := split_diff ij x F
  refine ⟨B,by rwa [b],fun Q => ?_⟩
  obtain ⟨U,V,_,g⟩ := split_diff ij x Q
  refine ⟨B*U-A*V,fun y fy => ?_⟩
  have a := e y
  rw [fx,fy,sub_zero] at a
  rw [g,map_sub,map_mul,map_mul]
  linear_combination -eval y V * a

end
end Curve

/-! ## Radial -/

namespace Curve
open MvPolynomial Finset
noncomputable section
abbrev RatSite := Fin 2 → ℚ
abbrev RF := Form ℚ
abbrev Exp := Fin 2 →₀ ℕ


def wt (e : Exp) := e 0 + e 1

lemma sum_wt (e : Exp) : (e.sum fun _ n => n) = wt e := by
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  rfl

lemma wt_le {F : RF} {e : Exp} (he : e ∈ F.support) : wt e ≤ F.totalDegree := by
  rw [←sum_wt]; exact le_totalDegree he

lemma mono_formula {R : Type} [CommSemiring R] (e : Exp) (c : R) :
    (monomial e c : Form R) = C c * (X 0 ^ e 0 * X 1 ^ e 1) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]

def ray (x : RatSite) (i : Fin 2) : Polynomial RF :=
  Polynomial.C (X i) * Polynomial.X + Polynomial.C (C (x i))

def radial (x : RatSite) : RF →+* Polynomial RF :=
  eval₂Hom (Polynomial.C.comp C) (ray x)

@[simp] lemma radial_C (x : RatSite) (c : ℚ) :
    radial x (C c) = Polynomial.C (C c) := eval₂Hom_C _ _ _

@[simp] lemma radial_X (x : RatSite) (i : Fin 2) :
    radial x (X i) = ray x i := eval₂Hom_X' _ _ _

lemma ray_le (x : RatSite) (i : Fin 2) : (ray x i).natDegree ≤ 1 := by
  unfold ray
  exact Polynomial.natDegree_add_le _ _ |>.trans (max_le
    (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))

lemma ray_pow_le (x : RatSite) (i : Fin 2) (n : ℕ) : (ray x i ^ n).natDegree ≤ n := by
  exact Polynomial.natDegree_pow_le.trans
    ((Nat.mul_le_mul_left _ (ray_le x i)).trans (by simp))

lemma ray_top (x : RatSite) (i : Fin 2) (n : ℕ) :
    (ray x i ^ n).coeff n = X i ^ n := by
  simpa [ray,Polynomial.coeff_C_mul_X] using
    (Polynomial.coeff_pow_of_natDegree_le (m:=n) (ray_le x i))

lemma radial_mono_le (x : RatSite) (e : Exp) (c : ℚ) :
    (radial x (monomial e c)).natDegree ≤ wt e := by
  rw [mono_formula,map_mul,radial_C,map_mul,map_pow,map_pow,radial_X,radial_X]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ray_pow_le _ _ _) (ray_pow_le _ _ _))

lemma radial_mono_top (x : RatSite) (e : Exp) (c : ℚ) :
    (radial x (monomial e c)).coeff (wt e) = monomial e c := by
  simp only [mono_formula,map_mul,radial_C,map_pow,radial_X,Polynomial.coeff_C_mul,wt]
  rw [Polynomial.coeff_mul_of_natDegree_le (ray_pow_le _ _ _) (ray_pow_le _ _ _),
    ray_top,ray_top]

lemma radial_sum (x : RatSite) (F : RF) :
    radial x F = ∑ e ∈ F.support, radial x (monomial e (coeff e F)) := by
  rw [← map_sum,← as_sum]

lemma radial_le (x : RatSite) (F : RF) :
    (radial x F).natDegree ≤ F.totalDegree := by
  rw [radial_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e he =>
    (radial_mono_le _ _ _).trans (wt_le he))

lemma radial_top (x : RatSite) {F : RF} (h : F ≠ 0) :
    (radial x F).coeff F.totalDegree ≠ 0 := by
  obtain ⟨e,he,a⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.mpr h)
    (fun f => f.sum fun _ n => n)
  have b : F.totalDegree = wt e := a.trans (sum_wt e)
  suffices coeff e ((radial x F).coeff F.totalDegree) ≠ 0 by
    exact fun z => this (by rw [z,coeff_zero])
  rw [radial_sum,Polynomial.finset_sum_coeff,coeff_sum,Finset.sum_eq_single_of_mem e he]
  · rw [b,radial_mono_top,coeff_monomial,if_pos rfl]
    exact mem_support_iff.mp he
  · intro f hf fe
    rcases (wt_le hf).eq_or_lt with g|g
    · rw [← g,radial_mono_top,coeff_monomial,if_neg fe]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((radial_mono_le _ _ _).trans_lt g),
        coeff_zero]

lemma radial_ne (x : RatSite) {F : RF} (h : F ≠ 0) : radial x F ≠ 0 := by
  intro e
  exact radial_top x h (by rw [e]; simp)

lemma radial_degree (x : RatSite) (F : RF) : (radial x F).natDegree = F.totalDegree := by
  by_cases h : F = 0
  · simp [h]
  exact (radial_le x F).antisymm (Polynomial.le_natDegree_of_ne_zero (radial_top x h))

lemma degree_prod {F G : RF} (f : F ≠ 0) (g : G ≠ 0) :
    (F*G).totalDegree = F.totalDegree + G.totalDegree := by
  rw [← radial_degree 0,map_mul,Polynomial.natDegree_mul (radial_ne _ f) (radial_ne _ g),
    radial_degree,radial_degree]

lemma irreducible_prime {F : RF} (h : Irreducible F) : Prime F := h.prime

end
end Curve

/-! ## Order -/

namespace Curve
open MvPolynomial Finset
noncomputable section

variable {x : RatSite} {F P : RF}

lemma radial_origin (x : RatSite) (F : RF) : (radial x F).coeff 0 = C (eval x F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h g => simp [h,g]
  | mul_X P i h =>
    rw [map_mul,radial_X,ray,mul_add,← mul_assoc,Polynomial.coeff_add,
       Polynomial.coeff_mul_X_zero,Polynomial.coeff_mul_C,h]
    simp

lemma radial_dir (x : RatSite) (F : RF) (j : Fin 2) :
    eval (Pi.single j 1) ((radial x F).coeff 1) = eval x (pderiv j F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h g => simp [h,g]
  | mul_X P i h =>
    rw [map_mul,radial_X,ray,mul_add,← mul_assoc,Polynomial.coeff_add,
      Polynomial.coeff_mul_X _ 0,Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,radial_origin]
    by_cases e : i = j
    · simp [e,pderiv_mul,h]; ring
    · simp [pderiv_mul,pderiv_X_of_ne e,Pi.single_eq_of_ne e,h]; ring

def Smooth (F : RF) (x : RatSite) := ∃ j, eval x (pderiv j F) ≠ 0

lemma radial_order_one (z : eval x F = 0) (sm : Smooth F x) :
    ∃ W : Polynomial RF, radial x F = Polynomial.X * W ∧ ¬Polynomial.X ∣ W := by
  have e : Polynomial.X ∣ radial x F := Polynomial.X_dvd_iff.mpr (by rw [radial_origin,z,map_zero])
  obtain ⟨W,h⟩ := e
  refine ⟨W,h,?_⟩
  intro t
  obtain ⟨j,hj⟩ := sm
  apply hj
  rw [← radial_dir,h,mul_comm,Polynomial.coeff_mul_X _ 0,Polynomial.X_dvd_iff.mp t,map_zero]

/-- Two adjacent layers of homogeneous forms about a smooth point cannot
contain a nonzero multiple of a curve of degree at least three. -/
theorem narrow_not_dvd {D : ℕ} (deg : 3 ≤ F.totalDegree) (z : eval x F = 0)
    (sm : Smooth F x) (ne : P ≠ 0) (lo : Polynomial.X^D ∣ radial x P)
    (hi : P.totalDegree ≤ D+1) : ¬ F ∣ P := by
  obtain ⟨W,e,u⟩ := radial_order_one z sm
  rintro ⟨G,rfl⟩
  obtain ⟨f,g⟩ := mul_ne_zero_iff.mp ne
  rw [degree_prod f g] at hi
  rw [map_mul,e,mul_comm Polynomial.X,mul_assoc] at lo
  have t := Polynomial.prime_X.pow_dvd_of_dvd_mul_left D u lo
  have b := Polynomial.natDegree_le_of_dvd t (mul_ne_zero Polynomial.X_ne_zero (radial_ne x g))
  rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_mul Polynomial.X_ne_zero
    (radial_ne x g),Polynomial.natDegree_X,radial_degree] at b
  omega

end
end Curve

/-! ## Project -/

namespace Curve
open MvPolynomial Finset
noncomputable section

def exps (a b : ℕ) : Exp := Finsupp.equivFunOnFinite.symm ![a,b]
@[simp] lemma exps0 (a b : ℕ) : exps a b 0 = a := rfl
@[simp] lemma exps1 (a b : ℕ) : exps a b 1 = b := rfl

lemma exp_ext {e f : Exp} (h : e 0 = f 0) (g : e 1 = f 1) : e=f := by
  ext i
  have : i=0 ∨ i=1 := by omega
  rcases this with rfl|rfl <;> assumption

abbrev Col (D : ℕ) := Fin (2*(D+1))

variable {D : ℕ}

def layer (c : Col D) : ℕ := (finProdFinEquiv.symm c).1.val
def indexB (c : Col D) : ℕ := (finProdFinEquiv.symm c).2.val
def mon (c : Col D) : Exp := exps (D-indexB c+layer c) (indexB c)

lemma layer_lt (c : Col D) : layer c < 2 := (finProdFinEquiv.symm c).1.isLt
lemma index_le (c : Col D) : indexB c ≤ D := Nat.le_of_lt_succ (finProdFinEquiv.symm c).2.isLt

lemma wt_mon (c : Col D) : wt (mon c) = D + layer c := by
  simp only [wt,mon,exps0,exps1]
  have := index_le c
  omega

lemma mon_inj : Function.Injective (mon (D:=D)) := by
  intro c t e
  have h := congrArg wt e
  rw [wt_mon,wt_mon] at h
  apply finProdFinEquiv.symm.injective
  refine Prod.ext (Fin.ext (Nat.add_left_cancel h)) (Fin.ext ?_)
  exact congrArg (fun v : Exp => v 1) e

def translated {R : Type} [CommRing R] (x : Fin 2 → R) (e : Exp) : Form R :=
  (X 0-C (x 0)) ^ e 0 * (X 1-C (x 1)) ^ e 1

def project (x : RatSite) (v : Col D → ℚ) : RF :=
  ∑ c, C (v c) * translated x (mon c)

lemma ray_monomial (x : RatSite) (e : Exp) (a : ℚ) :
    radial x (C a * translated x e) =
      Polynomial.C (monomial e a) * Polynomial.X ^ wt e := by
  simp only [translated,map_mul,map_pow,map_sub,radial_C,radial_X,ray,
    add_sub_cancel_right,mono_formula,wt,pow_add,mul_pow]
  ring

lemma project_ne (x : RatSite) {v : Col D → ℚ} (hv : v ≠ 0) : project x v ≠ 0 := by
  intro h
  have g := congrArg (fun F => Polynomial.eval 1 (radial x F)) h
  simp only [project,map_sum,ray_monomial,Polynomial.eval_finset_sum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,one_pow,mul_one,map_zero,
    Polynomial.eval_zero] at g
  apply hv
  ext c
  have t := congrArg (coeff (mon c)) g
  simp only [coeff_sum,coeff_monomial,mon_inj.eq_iff,coeff_zero] at t
  simpa using t

lemma project_degree (x : RatSite) (v : Col D → ℚ) :
    (project x v).totalDegree ≤ D+1 := by
  rw [← radial_degree x,project,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro c _
  rw [ray_monomial]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [Polynomial.natDegree_X_pow,wt_mon]
  have := layer_lt c
  omega

theorem project_independent {x : RatSite} {F : RF} (deg : 3 ≤ F.totalDegree)
    (z : eval x F = 0) (sm : Smooth F x) {v : Col D → ℚ} (hv : v ≠ 0) :
    ¬ F ∣ project x v := by
  apply narrow_not_dvd deg z sm (project_ne x hv) _ (project_degree x v)
  rw [project,map_sum]
  apply dvd_sum
  intro c _
  rw [ray_monomial,wt_mon,pow_add]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

end
end Curve

/-! ## Space -/

namespace Curve
open MvPolynomial Finset Module
noncomputable section

abbrev Space (n : ℕ) := ↥(restrictTotalDegree (Fin 2) ℚ n)
def exponents (n : ℕ) : Set Exp := {e | (e.sum fun _ d => d) ≤ n}
abbrev Triangle (n : ℕ) := Σ i : Fin (n+1), Fin (i.val+1)

def triMap (n : ℕ) (e : exponents n) : Triangle n :=
  ⟨⟨wt e.val,Nat.lt_succ_of_le ((sum_wt e.val) ▸ (show (e.val.sum fun _ d => d) ≤ n from e.2))⟩,
    ⟨e.val 0,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩

def triInv (n : ℕ) (p : Triangle n) : exponents n :=
  ⟨exps p.2.val (p.1.val-p.2.val),by
    change (exps _ _).sum _ ≤ n
    rw [sum_wt,wt,exps0,exps1]
    have := p.2.isLt
    omega⟩

lemma fin_match {a b : ℕ} {i : Fin a} {j : Fin b} (h : a=b) (e : i.val=j.val) :
    HEq i j := by
  subst b
  exact heq_of_eq (Fin.ext e)

def triEquiv (n : ℕ) : exponents n ≃ Triangle n where
  toFun := triMap n
  invFun := triInv n
  left_inv := by
    intro e
    apply Subtype.ext
    apply exp_ext
    · rfl
    · change wt e.val - e.val 0 = e.val 1
      unfold wt
      omega
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨b,hb⟩⟩
    apply Sigma.ext
    · apply Fin.ext
      change b + (i-b) = i
      change b < i+1 at hb
      omega
    · apply fin_match
      · change b+(i-b)+1 = i+1
        change b < i+1 at hb
        omega
      · rfl

lemma dim_space (n : ℕ) :
    finrank ℚ (Space n) * 2 = (n+1)*(n+2) := by
  letI : Fintype (exponents n) := Fintype.ofEquiv _ (triEquiv n).symm
  have a : finrank ℚ (Space n) = Fintype.card (Triangle n) :=
    (finrank_eq_card_basis (basisRestrictSupport ℚ (exponents n))).trans
      (Fintype.card_congr (triEquiv n))
  rw [a,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),add_mul,Finset.sum_range_id_mul_two,
    Nat.add_sub_cancel]
  ring

lemma bound_space {n : ℕ} (P : Space n) : P.val.totalDegree ≤ n :=
  (mem_restrictTotalDegree _ _ _).mp P.property

def pack {n : ℕ} (P : RF) (h : P.totalDegree ≤ n) : Space n :=
  ⟨P,(mem_restrictTotalDegree _ _ _).mpr h⟩

end
end Curve

/-! ## Interpolate -/

namespace Curve
open MvPolynomial Finset Module
noncomputable section

lemma separate (x y : RatSite) (h : x ≠ y) :
    ∃ L : RF, L.totalDegree ≤ 1 ∧ eval x L = 1 ∧ eval y L = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨C ((x i-y i)⁻¹) * (X i-C (y i)),?_,?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C,zero_add]
      exact (totalDegree_sub _ _).trans (by simp))
  · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
  · simp

variable {I : Type} [Fintype I] {w : I → RatSite}

lemma isolate (hw : Function.Injective w) (i : I) :
    ∃ P : RF, P.totalDegree ≤ Fintype.card I ∧ eval (w i) P = 1 ∧
      ∀ r : I, r ≠ i → eval (w r) P = 0 := by
  classical
  have ex (j : I) : ∃ L : RF, L.totalDegree ≤ 1 ∧ eval (w i) L = 1 ∧
      (j ≠ i → eval (w j) L = 0) := by
    by_cases e : j=i
    · exact ⟨1,by simp,by simp,by simp [e]⟩
    obtain ⟨L,h,a,b⟩ := separate (w i) (w j) (hw.ne (Ne.symm e))
    exact ⟨L,h,a,fun _ => b⟩
  choose L h a b using ex
  refine ⟨∏ j, L j,?_,?_,?_⟩
  · apply (totalDegree_finset_prod _ _).trans
    exact (sum_le_sum (fun j _ => h j)).trans (by simp)
  · simp [a]
  · intro r e
    rw [map_prod]
    exact prod_eq_zero (mem_univ r) (b r e)

def evaluate (w : I → RatSite) (n : ℕ) : Space n →ₗ[ℚ] (I → ℚ) where
  toFun P i := eval (w i) P.val
  map_add' P Q := by ext; simp
  map_smul' a P := by ext; simp [MvPolynomial.smul_eq_C_mul]

theorem evaluate_surjective (hw : Function.Injective w) {n : ℕ} (hn : Fintype.card I ≤ n) :
    Function.Surjective (evaluate w n) := by
  classical
  intro u
  choose P deg ev other using isolate hw
  have le : (∑ i, C (u i) * P i).totalDegree ≤ n := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simpa using (deg i).trans hn)
  refine ⟨pack _ le,?_⟩
  funext i
  change eval (w i) (∑ j, C (u j) * P j) = u i
  rw [map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · simp [ev]
  · intro j _ e
    simp [other j i e.symm]

theorem evaluate_rank (hw : Function.Injective w) {n : ℕ} (hn : Fintype.card I ≤ n) :
    Fintype.card I + finrank ℚ (LinearMap.ker (evaluate w n)) = finrank ℚ (Space n) := by
  have h := LinearMap.finrank_range_add_finrank_ker (evaluate w n)
  rw [LinearMap.range_eq_top.mpr (evaluate_surjective hw hn),finrank_top,finrank_pi] at h
  exact h

end
end Curve

/-! ## Relations -/

namespace Curve
open MvPolynomial Finset Module
noncomputable section

abbrev Uk (F G : RF) (t : ℕ) := Space (G.totalDegree+t) × Space (F.totalDegree+t)
abbrev level (F G : RF) (t : ℕ) := F.totalDegree + G.totalDegree + t

lemma combo_deg (F G : RF) (t : ℕ) (u : Uk F G t) :
    (F*u.1.val+G*u.2.val).totalDegree ≤ level F G t := by
  have a := bound_space u.1
  have b := bound_space u.2
  unfold level
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_mul _ _).trans (by omega)) ((totalDegree_mul _ _).trans (by omega))

def combine (F G : RF) (t : ℕ) : Uk F G t →ₗ[ℚ] Space (level F G t) where
  toFun u := pack _ (combo_deg F G t u)
  map_add' u v := by apply Subtype.ext; simp [pack]; ring
  map_smul' a u := by apply Subtype.ext; simp [pack,MvPolynomial.smul_eq_C_mul]; ring

def relation (F G : RF) (t : ℕ) : Space t →ₗ[ℚ] Uk F G t where
  toFun P :=
    (pack (-(G*P.val)) (by
      rw [totalDegree_neg]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add_left (bound_space P) _)),
     pack (F*P.val) ((totalDegree_mul _ _).trans (Nat.add_le_add_left (bound_space P) _)))
  map_add' u v := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [pack] <;> ring
  map_smul' a u := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [pack,MvPolynomial.smul_eq_C_mul] <;> ring

variable {F G : RF}

lemma relations_cover (h : Irreducible F) (notdiv : ¬F ∣ G) (t : ℕ) :
    LinearMap.ker (combine F G t) ≤ LinearMap.range (relation F G t) := by
  intro u hu
  have e : F*u.1.val + G*u.2.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hu)
  have d : F ∣ G*u.2.val := by
    rw [eq_neg_of_add_eq_zero_right e]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  obtain ⟨W,w⟩ := (irreducible_prime h).dvd_or_dvd d |>.resolve_left notdiv
  have b : W.totalDegree ≤ t := by
    by_cases z : W = 0
    · simp [z]
    have a := bound_space u.2
    rw [w,degree_prod h.ne_zero z] at a
    omega
  apply LinearMap.mem_range.mpr
  refine ⟨pack W b,?_⟩
  apply Prod.ext
  · apply Subtype.ext
    change -(G*W) = u.1.val
    apply mul_left_cancel₀ h.ne_zero
    rw [w] at e
    linear_combination -e
  · exact Subtype.ext w.symm

lemma relation_rank (h : Irreducible F) (notdiv : ¬F ∣ G) (t : ℕ) :
    finrank ℚ (Space (G.totalDegree+t)) + finrank ℚ (Space (F.totalDegree+t)) ≤
      finrank ℚ (LinearMap.range (combine F G t)) + finrank ℚ (Space t) := by
  rw [← finrank_prod,← LinearMap.finrank_range_add_finrank_ker (combine F G t)]
  exact Nat.add_le_add_left ((Submodule.finrank_mono (relations_cover h notdiv t)).trans
    (LinearMap.finrank_range_le _)) _

end
end Curve

/-! ## Bezout -/

namespace Curve
open MvPolynomial Module
noncomputable section

variable {F G : RF} {I : Type} [Fintype I] {z : I → RatSite}

omit [Fintype I] in
lemma combination_vanish (zeroF : ∀ i, eval (z i) F = 0) (zeroG : ∀ i, eval (z i) G = 0)
    (t : ℕ) :
    LinearMap.range (combine F G t) ≤ LinearMap.ker (evaluate z (level F G t)) := by
  intro v hv
  obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp hv
  apply LinearMap.mem_ker.mpr
  funext i
  change eval (z i) (F*u.1.val + G*u.2.val) = 0
  simp [zeroF,zeroG]

lemma hilbert_count (A B t : ℕ)
    (h : t + finrank ℚ (Space (B+t)) + finrank ℚ (Space (A+t)) ≤
      finrank ℚ (Space (A+B+t)) + finrank ℚ (Space t)) :
    t ≤ A*B := by
  have e := Nat.mul_le_mul_right 2 h
  rw [add_mul,add_mul,add_mul (finrank ℚ (Space (A+B+t))),dim_space,dim_space,dim_space,dim_space] at e
  nlinarith only [e]

/-- Affine Bézout bound for distinct rational points. -/
theorem bezout (h : Irreducible F) (nd : ¬ F ∣ G) (inj : Function.Injective z)
    (zeroF : ∀ i, eval (z i) F = 0) (zeroG : ∀ i, eval (z i) G = 0) :
    Fintype.card I ≤ F.totalDegree*G.totalDegree := by
  let t := Fintype.card I
  have c := relation_rank h nd t
  have d := Submodule.finrank_mono (combination_vanish zeroF zeroG t)
  have b : Fintype.card I ≤ level F G t := Nat.le_add_left _ _
  have a := evaluate_rank inj b
  apply hilbert_count
  change t + _ + _ ≤ finrank ℚ (Space (level F G t)) + finrank ℚ (Space t)
  dsimp only [t] at *
  omega

theorem projection_bound {x : RatSite} {D : ℕ} (h : Irreducible F)
    (deg : 3 ≤ F.totalDegree) (zx : eval x F = 0) (sm : Smooth F x)
    (inj : Function.Injective z) (zeroF : ∀ i, eval (z i) F = 0)
    {v : Col D → ℚ} (hv : v ≠ 0) (zeroP : ∀ i, eval (z i) (project x v) = 0) :
    Fintype.card I ≤ F.totalDegree*(D+1) :=
  (bezout h (project_independent deg zx sm hv) inj zeroF zeroP).trans
    (Nat.mul_le_mul_left _ (project_degree x v))

end
end Curve

/-! ## Partial -/

namespace Curve
open MvPolynomial Finset
noncomputable section

lemma coeff_euler (F : RF) (i : Fin 2) (e : Exp) :
    coeff e (X i * pderiv i F) = e i • coeff e F := by
  induction F using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [X_mul_pderiv_monomial,coeff_smul]
    by_cases h : a=e <;> simp [coeff_monomial,h]
  | add P Q h k =>
    rw [map_add,mul_add,coeff_add,h,k,coeff_add,smul_add]

lemma nonzero_partial {F : RF} (h : 0 < F.totalDegree) :
    ∃ i : Fin 2, pderiv i F ≠ 0 := by
  by_contra! z
  have b : F.totalDegree ≤ 0 := by
    apply Finset.sup_le
    intro e he
    have hi (i : Fin 2) : e i = 0 := by
      have t := coeff_euler F i e
      rw [z,mul_zero,coeff_zero,nsmul_eq_mul] at t
      have a := (mul_eq_zero.mp t.symm).resolve_right (mem_support_iff.mp he)
      exact_mod_cast a
    rw [sum_wt,wt,hi,hi]
  omega

lemma partial_degree {F : RF} {i : Fin 2} (h : pderiv i F ≠ 0) :
    (pderiv i F).totalDegree < F.totalDegree := by
  have b : (X i * pderiv i F).totalDegree ≤ F.totalDegree := by
    apply Finset.sup_le
    intro e he
    apply le_totalDegree
    rw [mem_support_iff] at he ⊢
    intro a
    exact he (by rw [coeff_euler,a,smul_zero])
  rw [degree_prod (X_ne_zero i) h,totalDegree_X] at b
  omega

lemma small_not_dvd {F G : RF} (f : F ≠ 0) (g : G ≠ 0)
    (h : G.totalDegree < F.totalDegree) : ¬ F ∣ G := by
  rintro ⟨P,rfl⟩
  rw [degree_prod f (mul_ne_zero_iff.mp g).2] at h
  omega

def rat (x : Site) : RatSite := fun i => (x i:ℚ)

lemma rat_inj : Function.Injective rat := by
  intro x y h
  ext i
  exact_mod_cast (show (x i:ℚ) = y i from congrFun h i)

lemma count_common {F G : RF} (h : Irreducible F) (g : G ≠ 0)
    (d : G.totalDegree < F.totalDegree) (S : Finset Site)
    (f : ∀ x ∈ S, eval (rat x) F = 0) (z : ∀ x ∈ S, eval (rat x) G = 0) :
    S.card ≤ F.totalDegree^2 := by
  have b := bezout (z:=fun x : S => rat x.val) h (small_not_dvd h.ne_zero g d)
    (rat_inj.comp Subtype.val_injective) (fun x => f x x.property) (fun x => z x x.property)
  rw [Fintype.card_coe] at b
  exact b.trans (by rw [sq]; exact Nat.mul_le_mul_left _ d.le)

open scoped Classical in
theorem singular_bound {F : RF} (h : Irreducible F) (deg : 0 < F.totalDegree)
    (S : Finset Site) (f : ∀ x ∈ S, eval (rat x) F = 0) :
    (S.filter fun x => ¬ Smooth F (rat x)).card ≤ F.totalDegree^2 := by
  obtain ⟨i,g⟩ := nonzero_partial deg
  apply count_common h g (partial_degree g)
  · exact fun x hx => f x (mem_filter.mp hx).1
  · exact fun x hx => by
      by_contra n
      exact (mem_filter.mp hx).2 ⟨i,n⟩

end
end Curve
