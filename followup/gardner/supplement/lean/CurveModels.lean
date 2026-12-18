import CurveAlgebra
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

/-! ## Det -/

namespace Curve
open MvPolynomial Finset
noncomputable section

variable {m : ℕ} {i j : Fin 2} {p d : ℤ}

def values (z : Fin m → Site) (P : Fin m → Form ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun a b => eval (z a) (P b)

lemma peel (hp : Prime p) (ij : i ≠ j) (pd : p ∣ d) (F : Form ℤ)
    (z : Fin (m+1) → Site) (P : Fin (m+1) → Form ℤ)
    (same : ∀ a b, Same d (z a) (z b)) (zero : ∀ a, eval (z a) F = 0)
    (smooth : ¬p ∣ eval (z 0) (pderiv j F)) :
    ∃ (u : ℤ) (R : Fin (m+1) → Form ℤ) (L : Matrix (Fin (m+1)) (Fin (m+1)) ℤ),
      (¬p ∣ u) ∧ L.det = u * (values z P).det ∧
      ∀ a : Fin m, ∀ b, L a.succ b =
        (z a.succ i - z 0 i) * eval (z a.succ) (R b) := by
  obtain ⟨B,b,t⟩ := eliminate ij (zero 0) smooth
  choose R hR using fun c => t (P c)
  let v (a : Fin (m+1)) := if a=0 then (1:ℤ) else eval (z a) B
  let M := Matrix.of fun a c => v a * values z P a c
  let L := Matrix.of fun a c => if a=0 then values z P 0 c
    else (z a i - z 0 i) * eval (z a) (R c)
  refine ⟨∏ a, v a,R,L,?_,?_,?_⟩
  · rw [hp.dvd_finset_prod_iff]
    rintro ⟨a,_,ha⟩
    unfold v at ha
    split at ha
    · exact hp.not_dvd_one ha
    · exact (same a 0).unit_at pd b ha
  · have e : L.det = M.det := by
      apply Matrix.det_eq_of_forall_row_eq_smul_add_const (fun a => if a=0 then 0 else -v a)
        0 (by simp)
      intro a c
      by_cases e : a = 0
      · simp [e,L,M,v]
      · simp only [L,M,v,values,Matrix.of_apply,if_neg e,if_pos rfl,if_true,one_mul]
        rw [← hR c (z a) (zero a)]
        ring
    exact e.trans (Matrix.det_mul_column _ _)
  · intro a c
    simp [L]

/-- Divisibility in any residue class of integral smooth points. -/
lemma det_dvd (hp : Prime p) (ij : i ≠ j) (pd : p ∣ d) {a : ℕ} (ad : p^a = d)
    (F : Form ℤ) (z : Fin m → Site) (P : Fin m → Form ℤ)
    (same : ∀ r s, Same d (z r) (z s)) (zero : ∀ r, eval (z r) F = 0)
    (smooth : ∀ r, ¬p ∣ eval (z r) (pderiv j F)) :
    d^(m.choose 2) ∣ (values z P).det := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨u,R,L,hu,e,g⟩ := peel hp ij pd F z P same zero (smooth 0)
    suffices h : d^((m+1).choose 2) ∣ L.det by
      rw [e,← ad,← pow_mul] at h
      rw [← ad,← pow_mul]
      exact hp.pow_dvd_of_dvd_mul_left _ hu h
    rw [Matrix.det_succ_row_zero,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]
    apply Finset.dvd_sum
    intro c _
    apply dvd_mul_of_dvd_right
    let w : Fin m → Site := fun r => z r.succ
    let Q : Fin m → Form ℤ := fun j => R (c.succAbove j)
    let v : Fin m → ℤ := fun r => w r i - z 0 i
    have e' : L.submatrix Fin.succ c.succAbove =
        Matrix.of fun r t => v r * values w Q r t := by
      ext r t
      exact g r (c.succAbove t)
    rw [e',Matrix.det_mul_column]
    apply mul_dvd_mul
    · have t := prod_dvd_prod_of_dvd (s:=univ) (fun _ : Fin m => d) v
        (fun r _ => same r.succ 0 i)
      simpa using t
    · exact ih w Q (fun r s => same r.succ s.succ) (fun r => zero r.succ)
        (fun r => smooth r.succ)

theorem smooth_class_det {a : ℕ} (hp : Prime p) (ha : 0 < a)
    (F : Form ℤ) (z : Fin m → Site) (P : Fin m → Form ℤ)
    (same : ∀ r s, Same (p^a) (z r) (z s)) (zero : ∀ r, eval (z r) F = 0)
    (r₀ : Fin m) (smooth : ¬p ∣ eval (z r₀) (pderiv j F)) :
    p^(a*(m.choose 2)) ∣ (values z P).det := by
  have pd : p ∣ p^a := dvd_pow_self _ ha.ne'
  obtain ⟨i,ij⟩ : ∃ i : Fin 2, i ≠ j := exists_ne _
  rw [pow_mul]
  exact det_dvd hp ij pd rfl F z P same zero (fun r => (same r r₀).unit_at pd smooth)

end
end Curve

/-! ## Matrix -/

namespace Curve
open Finset
noncomputable section


variable {I : Type} {n : ℕ}

def sample (A : I → Fin n → ℤ) (r : Fin n → I) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => A (r i) j

def DropRank (A : I → Fin n → ℤ) : Prop := ∀ r : Fin n → I, (sample A r).det = 0

theorem drop_of_relation (A : I → Fin n → ℤ) (v : Fin n → ℚ) (hv : v ≠ 0)
    (h : ∀ i, ∑ j, (A i j:ℚ)*v j = 0) : DropRank A := by
  intro r
  let M := (Int.castRingHom ℚ).mapMatrix (sample A r)
  have e : M.mulVec v = 0 := funext fun i => h (r i)
  have g := congrArg (fun w => M.adjugate.mulVec w) e
  change M.adjugate.mulVec (M.mulVec v) = M.adjugate.mulVec 0 at g
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec,Matrix.mulVec_zero] at g
  have b : M.det = 0 := (smul_eq_zero.mp g).resolve_right hv
  unfold M at b
  rw [← RingHom.map_det] at b
  exact_mod_cast (show ((sample A r).det:ℚ) = 0 from b)

def reduce (A : I → Fin (n+1) → ℤ) (r : I) (i : I) (j : Fin n) :=
  A r 0 * A i j.succ - A i 0 * A r j.succ

lemma drop_step {A : I → Fin (n+1) → ℤ} (h : DropRank A) (r : I) (pivot : A r 0 ≠ 0) :
    DropRank (reduce A r) := by
  intro f
  let w : Fin (n+1) → I := Fin.cons r f
  let v : Fin (n+1) → ℤ := Fin.cons 1 (fun _ => A r 0)
  let c : Fin (n+1) → ℤ := Fin.cons 0 (fun i => -A (f i) 0)
  let B := Matrix.of fun i j => v i * sample A w i j
  let M := Matrix.of fun i j => B i j + c i * B 0 j
  have d : M.det = 0 := by
    rw [Matrix.det_eq_of_forall_row_eq_smul_add_const (B:=B) c 0 (by simp [c]) (by intros; rfl)]
    unfold B
    rw [Matrix.det_mul_column,h w,mul_zero]
  have sub : M.submatrix (Fin.succAbove 0) Fin.succ = sample (reduce A r) f := by
    ext i j
    simp [M,B,w,c,v,sample,reduce,sub_eq_add_neg]
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ,sub] at d
  have a : ∀ i : Fin n, M i.succ 0 = 0 := by
    intro i
    simp [M,B,w,c,v,sample,mul_comm]
  have b : M 0 0 = A r 0 := by simp [M,B,w,c,v,sample]
  simp only [a,mul_zero,zero_mul,sum_const_zero,add_zero,b,Fin.val_zero,pow_zero,one_mul] at d
  exact (mul_eq_zero.mp d).resolve_left pivot

lemma abs_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma abs_prod {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih => rw [prod_insert h,prod_insert h,Int.natAbs_mul,ih]

theorem det_bound {b : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, (A i j).natAbs ≤ b) :
    A.det.natAbs ≤ n.factorial * b^n := by
  rw [Matrix.det_apply]
  apply (abs_sum _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), b^n := by
      apply sum_le_sum
      intro σ _
      have g : (∏ i, A (σ i) i).natAbs ≤ b^n := by
        rw [abs_prod]
        exact (prod_le_prod' (fun i _ => h (σ i) i)).trans (by simp)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with t|t <;> simpa [t] using g
    _ = _ := by simp [Fintype.card_perm]

end
end Curve

/-! ## Kernel -/

namespace Curve
open Finset
noncomputable section

variable {I : Type} {n : ℕ}

/-- Height exponent for a small nonzero vector in an integer matrix kernel. -/
def cost : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, t => 1+t+cost n (1+2*t)

theorem kernel {h : ℕ} (hh : 2 ≤ h) (hn : n ≤ h)
    (A : I → Fin n → ℤ) (sing : DropRank A)
    (t : ℕ) (size : ∀ i j, (A i j).natAbs ≤ h^t) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ i, ∑ j, A i j * v j = 0) ∧
      ∀ j, (v j).natAbs ≤ h^(cost n t) := by
  induction n generalizing t with
  | zero =>
    have a := sing Fin.elim0
    simp at a
  | succ n ih =>
    by_cases e : ∀ i, A i 0 = 0
    · refine ⟨fun j => if j=0 then 1 else 0,fun g => ?_,?_,?_⟩
      · have := congrFun g 0
        simp at this
      · intro i
        simp [Fin.sum_univ_succ,e]
      · intro j
        have a := Nat.one_le_pow (cost (n+1) t) h (by omega : 0<h)
        by_cases z : j = 0 <;> simp [z,a]
    push_neg at e
    obtain ⟨r,piv⟩ := e
    have b : ∀ i j, (reduce A r i j).natAbs ≤ h^(1+2*t) := by
      intro i j
      unfold reduce
      rw [sub_eq_add_neg]
      apply (Int.natAbs_add_le _ _).trans
      rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul]
      apply (Nat.add_le_add (Nat.mul_le_mul (size _ _) (size _ _))
        (Nat.mul_le_mul (size _ _) (size _ _))).trans
      rw [← two_mul,pow_add,pow_one,two_mul t,pow_add]
      exact Nat.mul_le_mul_right _ hh
    obtain ⟨u,ne,rel,ub⟩ := ih (by omega) (reduce A r) (drop_step sing r piv) _ b
    let w := ∑ j : Fin n, A r j.succ * u j
    let v : Fin (n+1) → ℤ := Fin.cons (-w) (fun j => A r 0 * u j)
    refine ⟨v,?_,?_,?_⟩
    · intro z
      apply ne
      funext j
      have a := congrFun z j.succ
      simp only [v,Fin.cons_succ,Pi.zero_apply] at a
      exact (mul_eq_zero.mp a).resolve_left piv
    · intro i
      rw [Fin.sum_univ_succ]
      simp only [v,Fin.cons_zero,Fin.cons_succ,w,mul_neg,mul_sum,← sum_neg_distrib,← sum_add_distrib]
      refine Eq.trans (sum_congr rfl ?_) (rel i)
      intro j _
      unfold reduce
      ring
    · have le (j k) : (A r j * u k).natAbs ≤ h^t*h^(cost n (1+2*t)) := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (size r j) (ub k)
      intro j
      rw [cost,pow_add,pow_add,pow_one,mul_assoc]
      cases j using Fin.cases with
      | zero =>
        simp only [v,Fin.cons_zero,Int.natAbs_neg,w]
        apply (abs_sum _ _).trans
        apply (sum_le_sum (fun j _ => le j.succ j)).trans
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      | succ j =>
        simp only [v,Fin.cons_succ]
        exact (le 0 j).trans (Nat.le_mul_of_pos_left _ (by omega))

end
end Curve

/-! ## Cloud -/

namespace Curve
open MvPolynomial Finset
noncomputable section

def width (d : ℕ) := Fintype.card (Triangle d)

def orderExp (d : ℕ) : Fin (width d) ≃ (exponents d) :=
  (Fintype.equivFin (Triangle d)).symm.trans (triEquiv d).symm

variable {d : ℕ} {R : Type} [CommRing R]

def monId (i : Fin (width d)) : Exp := (orderExp d i).val

lemma monId_inj : Function.Injective (monId (d:=d)) :=
  Subtype.val_injective.comp (orderExp d).injective

lemma monId_le (i : Fin (width d)) : wt (monId i) ≤ d := by
  rw [← sum_wt]; exact (orderExp d i).property

lemma monId_surj {e : Exp} (h : wt e ≤ d) : ∃ i : Fin (width d), monId i = e := by
  rw [← sum_wt] at h
  obtain ⟨i,a⟩ := (orderExp d).surjective ⟨e,h⟩
  exact ⟨i,congrArg Subtype.val a⟩

def build (v : Fin (width d) → R) : Form R := ∑ i, monomial (monId i) (v i)

lemma build_coeff (v : Fin (width d) → R) (i : Fin (width d)) :
    coeff (monId i) (build v) = v i := by
  simp [build,coeff_sum,coeff_monomial,monId_inj.eq_iff]

lemma build_ne {v : Fin (width d) → R} (hv : v ≠ 0) : build v ≠ 0 := by
  intro h
  apply hv
  ext i
  rw [← build_coeff v i,h,coeff_zero]
  rfl

lemma build_degree (v : Fin (width d) → R) : (build v).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_monomial_le _ _).trans ((sum_wt _).le.trans (monId_le i))

lemma build_exact (F : RF) (deg : F.totalDegree ≤ d) :
    build (fun i : Fin (width d) => coeff (monId i) F) = F := by
  ext e
  by_cases a : wt e ≤ d
  · obtain ⟨i,rfl⟩ := monId_surj a
    exact build_coeff _ _
  · have zero (G : RF) (le : G.totalDegree ≤ d) : coeff e G = 0 := by
      by_contra n
      exact a ((wt_le (mem_support_iff.mpr n)).trans le)
    rw [zero _ (build_degree _),zero F deg]

lemma build_eval (v : Fin (width d) → R) (x : Fin 2 → R) :
    eval x (build v) = ∑ i, (x 0 ^ monId i 0 * x 1 ^ monId i 1) * v i := by
  simp only [build,map_sum,mono_formula,map_mul,map_pow,eval_C,eval_X]
  exact sum_congr rfl fun i _ => mul_comm _ _

def cloud (d : ℕ) (x : Site) (i : Fin (width d)) :=
  x 0 ^ monId i 0 * x 1 ^ monId i 1

lemma cloud_drop {F : RF} (f : F ≠ 0) (deg : F.totalDegree ≤ d) (S : Finset Site)
    (zero : ∀ x ∈ S, eval (rat x) F = 0) :
    DropRank (fun x : S => cloud d x.val) := by
  let v := fun i : Fin (width d) => coeff (monId i) F
  have e : build v = F := build_exact F deg
  apply drop_of_relation _ v
  · intro a
    apply f
    rw [← e,a]
    simp [build]
  · intro x
    have g := zero x x.property
    rw [← e,build_eval] at g
    simpa only [cloud,Int.cast_mul,Int.cast_pow,rat] using g

end
end Curve

/-! ## Model -/

namespace Curve
open MvPolynomial Finset
noncomputable section

variable {h t d : ℕ}

def InBox (h t : ℕ) (x : Site) := ∀ i, (x i).natAbs ≤ h^t

lemma power_bound {x : Site} (hh : 1 ≤ h) (hx : InBox h t x) {e : Exp} (de : wt e ≤ d) :
    (x 0 ^ e 0 * x 1 ^ e 1).natAbs ≤ h^(t*d) := by
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (hx 0) _) (Nat.pow_le_pow_left (hx 1) _)).trans
  rw [← pow_add,pow_mul]
  exact Nat.pow_le_pow_right (one_le_pow₀ hh) de

def complexity (d t : ℕ) := 1 + (cost (width d) (t*d) + 1 + t*d)

lemma gradient_bound (hh : 2 ≤ h) (hd : d ≤ h) (hw : width d ≤ h)
    {v : Fin (width d) → ℤ} (small : ∀ i, (v i).natAbs ≤ h^(cost (width d) (t*d)))
    {x : Site} (hx : InBox h t x) (l : Fin 2) :
    (eval x (pderiv l (build v))).natAbs ≤ h^(complexity d t) := by
  unfold build
  rw [map_sum,map_sum]
  refine (abs_sum _ _).trans ?_
  let b := cost (width d) (t*d)
  have line (i : Fin (width d)) : (eval x (pderiv l (monomial (monId i) (v i)))).natAbs ≤
      h^(b+1+t*d) := by
    have a := monId_le i
    have m : monId i l ≤ h := by
      have : l=0 ∨ l=1 := by omega
      unfold wt at a
      rcases this with rfl|rfl <;> omega
    have w : wt (monId i - Finsupp.single l 1) ≤ d := by
      unfold wt at *
      simp only [Finsupp.tsub_apply]
      omega
    rw [pderiv_monomial,mono_formula,map_mul,eval_C,map_mul,map_pow,map_pow,eval_X,eval_X,
      Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,pow_add,pow_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul (small i) m) (power_bound (by omega) hx w)
  apply (sum_le_sum (fun i _ => line i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,complexity,pow_add h 1,pow_one]
  exact Nat.mul_le_mul_right _ hw

def overQ (P : Form ℤ) : RF := MvPolynomial.map (Int.castRingHom ℚ) P

lemma rat_eval (P : Form ℤ) (x : Site) : eval (rat x) (overQ P) = (eval x P : ℚ) := by
  rw [overQ,eval_map]
  exact (eval₂_comp (Int.castRingHom ℚ) x P).symm

lemma overQ_deriv (P : Form ℤ) (l : Fin 2) :
    pderiv l (overQ P) = overQ (pderiv l P) := pderiv_map

lemma overQ_build (v : Fin (width d) → ℤ) :
    overQ (build v) = build (fun i => (v i:ℚ)) := by
  simp [overQ,build]

/-- Only the auxiliary equation needs polynomially bounded coefficients. -/
theorem model (hh : 2 ≤ h) (hd : d ≤ h) (hw : width d ≤ h)
    {F : RF} (f : Irreducible F) (deg : F.totalDegree = d)
    (S : Finset Site) (ne : S.Nonempty) (box : ∀ x ∈ S, InBox h t x)
    (zero : ∀ x ∈ S, eval (rat x) F = 0) :
    ∃ (P : Form ℤ) (l : Fin 2), (∀ x ∈ S, eval x P = 0) ∧ P.totalDegree ≤ d ∧
      (∀ x ∈ S, (eval x (pderiv l P)).natAbs ≤ h^(complexity d t)) ∧
      (S.filter fun x => eval x (pderiv l P) = 0).card ≤ d^2 := by
  have b (x : S) (i : Fin (width d)) : (cloud d x.val i).natAbs ≤ h^(t*d) :=
    power_bound (by omega) (box x x.property) (monId_le i)
  obtain ⟨v,hv,r,sz⟩ := kernel hh hw _ (cloud_drop f.ne_zero deg.le S zero) _ b
  let P := build v
  have z (x : Site) (hx : x ∈ S) : eval x P = 0 := by
    rw [show P = build v from rfl, build_eval]
    exact r ⟨x,hx⟩
  have nz : overQ P ≠ 0 := by
    unfold P
    rw [overQ_build]
    apply build_ne
    intro a
    apply hv
    ext i
    exact_mod_cast (show (v i:ℚ) = 0 from congrFun a i)
  have pos : 0 < (overQ P).totalDegree := by
    obtain ⟨x,hx⟩ := ne
    have e : eval (rat x) (overQ P) = 0 := by rw [rat_eval,z x hx,Int.cast_zero]
    by_contra! c
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero c)
    rw [eq,eval_C] at e
    exact nz (eq.trans (by rw [e,map_zero]))
  obtain ⟨l,g⟩ := nonzero_partial pos
  have le : (overQ P).totalDegree ≤ F.totalDegree := by
    unfold P
    rw [deg,overQ_build]
    exact build_degree _
  refine ⟨P,l,z,build_degree _,fun x hx => gradient_bound hh hd hw sz (box x hx) l,?_⟩
  rw [← deg]
  apply count_common f g ((partial_degree g).trans_le le)
  · exact fun x hx => zero x (mem_filter.mp hx).1
  · intro x hx
    rw [overQ_deriv,rat_eval,(mem_filter.mp hx).2,Int.cast_zero]

end
end Curve

/-! ## Height -/

namespace Curve
open MvPolynomial Finset
noncomputable section

def common (x y : Site) := Nat.gcd (y 0 - x 0).natAbs (y 1 - x 1).natAbs
def spanSize (x y : Site) := max (y 0 - x 0).natAbs (y 1 - x 1).natAbs
def height (x y : Site) := spanSize x y / common x y
def step (x y : Site) (i : Fin 2) := (y i - x i) / (common x y:ℤ)

variable {x y : Site} {h t : ℕ}

lemma height_symm (x y : Site) : height x y = height y x := by
  unfold height spanSize common
  rw [← Int.natAbs_neg (y 0-x 0),← Int.natAbs_neg (y 1-x 1),neg_sub,neg_sub]

@[simp] lemma height_self (x : Site) : height x x = 0 := by simp [height,spanSize]

lemma common_dvd (x y : Site) (i : Fin 2) : common x y ∣ (y i - x i).natAbs := by
  have : i=0 ∨ i=1 := by omega
  rcases this with rfl|rfl
  · exact Nat.gcd_dvd_left _ _
  · exact Nat.gcd_dvd_right _ _

lemma step_mul (x y : Site) (i : Fin 2) :
    (common x y:ℤ) * step x y i = y i - x i :=
  Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (common_dvd x y i))

lemma delta_le (x y : Site) (i : Fin 2) : (y i - x i).natAbs ≤ spanSize x y := by
  have : i=0 ∨ i=1 := by omega
  rcases this with rfl|rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma some_delta (ne : y ≠ x) : ∃ i, 0 < (y i - x i).natAbs := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  exact ⟨i,Int.natAbs_pos.mpr (sub_ne_zero.mpr h)⟩

lemma common_pos (ne : y ≠ x) : 0 < common x y := by
  obtain ⟨i,h⟩ := some_delta ne
  exact Nat.pos_of_dvd_of_pos (common_dvd x y i) h

lemma common_le (ne : y ≠ x) : common x y ≤ spanSize x y := by
  obtain ⟨i,h⟩ := some_delta ne
  exact (Nat.le_of_dvd h (common_dvd x y i)).trans (delta_le _ _ _)

lemma height_pos (ne : y ≠ x) : 0 < height x y :=
  Nat.div_pos (common_le ne) (common_pos ne)

lemma step_le (ne : y ≠ x) (i : Fin 2) : (step x y i).natAbs ≤ height x y := by
  apply (Nat.le_div_iff_mul_le (common_pos ne)).mpr
  rw [Nat.mul_comm,← Int.natAbs_natCast (common x y),← Int.natAbs_mul,step_mul]
  exact delta_le _ _ _

lemma span_le (hh : 2 ≤ h) (a : InBox h t x) (b : InBox h t y) :
    spanSize x y ≤ h^(t+1) := by
  have f (i : Fin 2) : (y i - x i).natAbs ≤ h^(t+1) := by
    rw [sub_eq_add_neg,pow_succ]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_neg]
    exact (Nat.add_le_add (b i) (a i)).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hh)
  exact max_le (f _) (f _)

lemma height_le (hh : 2 ≤ h) (a : InBox h t x) (b : InBox h t y) :
    height x y ≤ h^(t+1) := (Nat.div_le_self _ _).trans (span_le hh a b)

end
end Curve

/-! ## Slice -/

namespace Curve
open MvPolynomial Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {i j : Fin 2} {x : Site}

def coord (j : Fin 2) (a : ZMod p) (l : Fin 2) : Polynomial (ZMod p) :=
  if l=j then Polynomial.X else Polynomial.C a

def slice (j : Fin 2) (a : ZMod p) : Form ℤ →+* Polynomial (ZMod p) :=
  eval₂Hom (Polynomial.C.comp (Int.castRingHom _)) (coord j a)

@[simp] lemma slice_C (j : Fin 2) (a : ZMod p) (c : ℤ) :
    slice j a (C c) = Polynomial.C (c:ZMod p) := eval₂Hom_C _ _ _

@[simp] lemma slice_X (j : Fin 2) (a : ZMod p) (l : Fin 2) :
    slice j a (X l) = coord j a l := eval₂Hom_X' _ _ _

lemma slice_deriv (j : Fin 2) (a : ZMod p) (P : Form ℤ) :
    Polynomial.derivative (slice j a P) = slice j a (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q f g => simp [f,g]
  | mul_X P l f =>
    rw [map_mul,Polynomial.derivative_mul,f,pderiv_mul]
    by_cases e : l=j
    · simp [e,coord]
    · simp [pderiv_X_of_ne e,coord,e]

lemma slice_eval (ij : i ≠ j) (x : Site) (P : Form ℤ) :
    Polynomial.eval (x j:ZMod p) (slice j (x i:ZMod p) P) = (eval x P : ZMod p) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q f g => simp [f,g]
  | mul_X P l f =>
    rw [map_mul,Polynomial.eval_mul,f,slice_X,coord,map_mul,eval_X,Int.cast_mul]
    split
    · next h => simp [h]
    · next h =>
      have l_eq : l=i := by omega
      simp [l_eq]

lemma coord_pow (j : Fin 2) (a : ZMod p) (l : Fin 2) (n : ℕ) :
    ((coord j a l)^n).natDegree ≤ n := by
  unfold coord
  split <;> simp

lemma slice_degree (j : Fin 2) (a : ZMod p) (P : Form ℤ) :
    (slice j a P).natDegree ≤ P.totalDegree := by
  have e : slice j a P = ∑ b ∈ P.support, slice j a (monomial b (coeff b P)) := by
    rw [← map_sum,← as_sum]
  rw [e]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro b hb
  rw [mono_formula,map_mul,slice_C,map_mul,map_pow,map_pow,slice_X,slice_X]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply Polynomial.natDegree_mul_le.trans
  exact (Nat.add_le_add (coord_pow _ _ _ _) (coord_pow _ _ _ _)).trans
    ((sum_wt b).symm.le.trans (le_totalDegree hb))

lemma good_root (ij : i ≠ j) (P : Form ℤ) (z : eval x P = 0)
    (u : ¬ (p:ℤ) ∣ eval x (pderiv j P)) :
    (x j:ZMod p) ∈ (slice j (x i:ZMod p) P).roots := by
  apply Polynomial.mem_roots'.mpr
  refine ⟨?_,by rw [Polynomial.IsRoot.def,slice_eval ij,z,Int.cast_zero]⟩
  intro e
  apply u
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← slice_eval ij,← slice_deriv,e,map_zero]
  simp

def residue (p : ℕ) (i j : Fin 2) (x : Site) : ZMod p × ZMod p := (x i,x j)

lemma residue_same (ij : i ≠ j) {y : Site} (e : residue p i j x = residue p i j y) :
    Same (p:ℤ) x y := by
  intro l
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  have : l = i ∨ l = j := by omega
  rcases this with rfl|rfl
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

theorem residue_count (ij : i ≠ j) (P : Form ℤ) (S : Finset Site)
    (z : ∀ x ∈ S, eval x P = 0) (u : ∀ x ∈ S, ¬ (p:ℤ) ∣ eval x (pderiv j P)) :
    (S.image (residue p i j)).card ≤ p*P.totalDegree := by
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (fun _ _ => mem_univ _)]
  apply le_trans _ (show (∑ _a : ZMod p, P.totalDegree) ≤ p*P.totalDegree by simp [ZMod.card])
  apply sum_le_sum
  intro a _
  apply le_trans _ ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' (slice j a P)).trans (slice_degree j a P)))
  apply card_le_card_of_injOn Prod.snd
  · intro w hw
    obtain ⟨b,e⟩ := mem_filter.mp hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp b
    rw [← e,Multiset.mem_toFinset]
    exact good_root ij P (z x hx) (u x hx)
  · intro v hv w hw t
    exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) t

end
end Curve
