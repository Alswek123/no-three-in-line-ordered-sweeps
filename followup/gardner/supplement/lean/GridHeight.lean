import CurveModels
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import GridCover
import GridConics
import GridJets
import GridLocal

/-! ## Pivot -/

namespace Fifths.Small
open MvPolynomial Module Finset
noncomputable section

variable {I : Type} {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- A set of at most dim V coordinates detects every nonzero vector. -/
lemma pivots (f : I → V →ₗ[ℚ] ℚ)
    (sep : ∀ x, (∀ i, f i x = 0) → x = 0) :
    ∃ s : Finset I, s.card ≤ finrank ℚ V ∧ ∀ x, (∀ i ∈ s, f i x = 0) → x = 0 := by
  classical
  have step (W : Submodule ℚ V) :
      ∃ s : Finset I, s.card ≤ finrank ℚ W ∧
        ∀ x ∈ W, (∀ i ∈ s, f i x = 0) → x = 0 := by
    induction W using WellFounded.induction (measure fun Z : Submodule ℚ V => finrank ℚ Z).wf with
    | h W ih =>
      by_cases e : W = ⊥
      · exact ⟨∅,by simp,fun x hx _ => by simpa [e] using hx⟩
      obtain ⟨x,hx,v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
      have t : ¬∀ i, f i x = 0 := fun h => v (sep x h)
      push_neg at t
      obtain ⟨i,u⟩ := t
      have l : W ⊓ LinearMap.ker (f i) < W := by
        refine lt_of_le_of_ne inf_le_left ?_
        exact fun g => u (LinearMap.mem_ker.mp ((Submodule.mem_inf.mp (g.ge hx)).2))
      obtain ⟨s,a,b⟩ := ih _ (Submodule.finrank_lt_finrank_of_lt l)
      refine ⟨insert i s,(card_insert_le ..).trans
        (Nat.succ_le_of_lt (a.trans_lt (Submodule.finrank_lt_finrank_of_lt l))),?_⟩
      intro y hy c
      exact b _ (Submodule.mem_inf.mpr ⟨hy,LinearMap.mem_ker.mpr (c _ (mem_insert_self ..))⟩)
        fun j hj => c _ (mem_insert_of_mem hj)
  obtain ⟨s,a,b⟩ := step ⊤
  rw [finrank_top] at a
  exact ⟨s,a,fun x => b x (Submodule.mem_top)⟩

end
end Fifths.Small

/-! ## Detect -/

namespace Fifths.Small
open MvPolynomial Module Finset
noncomputable section

variable {F : Curve.RF} {d : ℕ}

lemma width_eq (d : ℕ) : finrank ℚ (Curve.Space d) = Curve.width d := by
  letI : Fintype (Curve.exponents d) := Fintype.ofEquiv _ (Curve.triEquiv d).symm
  exact (finrank_eq_card_basis (basisRestrictSupport ℚ (Curve.exponents d))).trans
    (Fintype.card_congr (Curve.triEquiv d))

lemma width_formula (d : ℕ) : Curve.width d * 2 = (d+1)*(d+2) := by
  rw [← width_eq,Curve.dim_space]

def inspect (F : Curve.RF) (i : Fin (Curve.width (4*d))) :
    Curve.Space (2*d) →ₗ[ℚ] ℚ where
  toFun W := coeff (Curve.monId i) (F^2*W.val)
  map_add' W Z := by simp [mul_add,coeff_add]
  map_smul' c W := by
    change coeff _ (F^2 * (c • W.val)) = c • coeff _ _
    rw [mul_smul_comm,coeff_smul]

lemma square_detect (f : F ≠ 0) (deg : F.totalDegree = d) :
    ∃ s : Finset (Fin (Curve.width (4*d))), s.card ≤ Curve.width (2*d) ∧
      ∀ G : Curve.RF, G.totalDegree ≤ 4*d → F^2 ∣ G →
      (∀ i ∈ s, coeff (Curve.monId i) G = 0) → G = 0 := by
  have sep (W : Curve.Space (2*d)) (h : ∀ i, inspect (d:=d) F i W = 0) : W = 0 := by
    have b : (F^2*W.val).totalDegree ≤ 4*d :=
      (totalDegree_mul ..).trans ((Nat.add_le_add (totalDegree_pow _ _) (Curve.bound_space W)).trans
        (by rw [deg]; omega))
    have e : F^2*W.val = 0 := by
      rw [← Curve.build_exact _ b]
      change ∀ i : Fin (Curve.width (4*d)), coeff (Curve.monId i) (F^2*W.val) = 0 at h
      simp [Curve.build,h]
    exact Subtype.ext ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ f))
  obtain ⟨s,b,h⟩ := pivots _ sep
  rw [width_eq] at b
  refine ⟨s,b,fun G g ⟨W,e⟩ t => ?_⟩
  have r : W.totalDegree ≤ 2*d := by
    by_cases z : W = 0
    · simp [z]
    rw [e,sq,Curve.degree_prod (mul_ne_zero f f) z,Curve.degree_prod f f,deg] at g
    omega
  have k := h (Curve.pack W r) (fun i hi => by rw [e] at t; exact t i hi)
  have z : W = 0 := congrArg Subtype.val k
  rw [e,z,mul_zero]

end
end Fifths.Small

/-! ## Hole -/

namespace Fifths.Small
open Finset
noncomputable section

variable {d N : ℕ}

lemma size_gap (p : 20 < d) :
    (106*d)*(4*d^2+1) + (100*d)*Curve.width (2*d) < (100*d)*Curve.width (4*d) := by
  have e := width_formula (4*d)
  have f := width_formula (2*d)
  have b : 106*(4*d^2+1)+100*Curve.width (2*d) < 100*Curve.width (4*d) := by
    nlinarith only [p,e,f,show 0 ≤ d^2 from Nat.zero_le _]
  linarith only [Nat.mul_lt_mul_of_pos_left b (show 0 < d by omega)]

lemma width_small (p : 20 < d) (n : 2 ≤ N) : Curve.width (4*d) ≤ N^(2*d) := by
  have a : 4*d+2 ≤ 2^d := by
    induction d, p using Nat.le_induction with
    | base => decide
    | succ d h ih => rw [pow_succ]; omega
  have b := a.trans (Nat.pow_le_pow_left n d)
  rw [mul_comm 2,pow_mul]
  have t := Nat.mul_le_mul ((Nat.le_succ (4*d+1)).trans b) b
  nlinarith only [t,width_formula (4*d),Nat.zero_le (Curve.width (4*d))]

abbrev Vec (d N : ℕ) := Fin (Curve.width (4*d)) → Fin (N^(100*d))

lemma pigeon {Y : Type} [Fintype Y] (p : 20 < d) (n : 2 ≤ N)
    (k : Fintype.card Y = 4*d^2+1) (s : Finset (Fin (Curve.width (4*d))))
    (b : s.card ≤ Curve.width (2*d))
    (V : Vec d N → Y → Fin (N^(106*d))) :
    ∃ u v : Vec d N, u ≠ v ∧ V u = V v ∧ ∀ i ∈ s, u i = v i := by
  classical
  let T := (Y → Fin (N^(106*d))) × (s → Fin (N^(100*d)))
  let f (u : Vec d N) : T := (V u,fun i => u i.val)
  have z : Fintype.card T < Fintype.card (Vec d N) := by
    unfold T Vec
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,k,Fintype.card_coe]
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_lt_pow_right n ((Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _).trans_lt
      (size_gap p))
  have t : ¬ Function.Injective f := fun h => (not_le.mpr z) (Fintype.card_le_of_injective f h)
  unfold Function.Injective at t
  push_neg at t
  obtain ⟨u,v,e,r⟩ := t
  exact ⟨u,v,r,congrArg Prod.fst e,fun i hi => congrFun (congrArg Prod.snd e) ⟨i,hi⟩⟩

end
end Fifths.Small

/-! ## Vals -/

namespace Fifths.Small
open MvPolynomial Finset
noncomputable section

variable {d N : ℕ} {S : Finset Site}

def values (u : Vec d N) (x : Site) :=
  ∑ i, (x 0).natAbs ^ Curve.monId i 0 * (x 1).natAbs ^ Curve.monId i 1 * (u i).val

lemma values_bound (p : 20 < d) (n : 2 ≤ N) (u : Vec d N) {x : Site}
    (a : x ∈ board N) : values u x < N^(106*d) := by
  have b (j) : (x j).natAbs ≤ N := by have := mem_board.mp a j; omega
  let W := Curve.width (4*d)
  have v (i : Fin W) :
      (x 0).natAbs ^ Curve.monId i 0 * (x 1).natAbs ^ Curve.monId i 1 * (u i).val <
      N^(4*d) * N^(100*d) := by
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left (u i).isLt (by positivity : 0 < N^(4*d)))
    apply Nat.mul_le_mul_right
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left (b 0) _) (Nat.pow_le_pow_left (b 1) _)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (Curve.monId_le i)
  have l : 0 < W := by
    unfold W
    have h := width_formula (4*d)
    nlinarith
  have y : values u x < ∑ _ : Fin W, N^(4*d)*N^(100*d) :=
    sum_lt_sum_of_nonempty ⟨⟨0,l⟩,mem_univ _⟩ fun i _ => v i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at y
  exact y.trans_le ((Nat.mul_le_mul_right _ (width_small p n)).trans_eq (by
    rw [← pow_add,← pow_add]; congr 1; omega))

def diff (u v : Vec d N) (i : Fin (Curve.width (4*d))) : ℤ := (u i).val - (v i).val

lemma diff_model (p : 20 < d) (n : 2 ≤ N) (a : S ⊆ board N)
    (k : S.card = 4*d^2+1) (s : Finset (Fin (Curve.width (4*d))))
    (b : s.card ≤ Curve.width (2*d)) :
    ∃ w : Fin (Curve.width (4*d)) → ℤ, w ≠ 0 ∧
      (∀ x ∈ S, eval x (Curve.build w) = 0) ∧ (∀ i ∈ s, w i = 0) ∧
      ∀ i, (w i).natAbs ≤ N^(100*d) := by
  let V (u : Vec d N) (x : S) : Fin (N^(106*d)) :=
    ⟨values u x.val, values_bound p n u (a x.property)⟩
  obtain ⟨u,v,t,h,r⟩ := pigeon p n (by simpa : Fintype.card S = 4*d^2+1) s b V
  refine ⟨diff u v,?_,?_,?_,?_⟩
  · intro z
    apply t
    ext i
    have e : (u i).val - ((v i).val:ℤ) = 0 := congrFun z i
    omega
  · intro x hx
    have e : values u x = values v x := congrArg Fin.val (congrFun h ⟨x,hx⟩)
    have g := congrArg (fun n : ℕ => (n:ℤ)) e
    have c (j) : ((x j).natAbs:ℤ) = x j := by
      rw [Int.natCast_natAbs,abs_of_nonneg (mem_board.mp (a hx) j).1]
    simp only [values,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,c] at g
    rw [Curve.build_eval]
    simp only [diff,mul_sub,sum_sub_distrib,g,sub_self]
  · intro i hi
    simp [diff,r i hi]
  · intro i
    unfold diff
    have := (u i).isLt
    have := (v i).isLt
    omega

end
end Fifths.Small

/-! ## Low -/

namespace Fifths.Small
open MvPolynomial Finset
noncomputable section

variable {d N : ℕ} {S : Finset Site} {F : Poly}

/-- An integral model with coefficient height singly exponential in d log N.
The given irreducible component occurs exactly once. -/
theorem low_model (p : 20 < d) (n : 2 ≤ N) (a : S ⊆ board N)
    (k : 4*d^2 < S.card) (f : Irreducible F) (deg : F.totalDegree = d)
    (z : ∀ x ∈ S, eval (Curve.rat x) F = 0) :
    ∃ w : Fin (Curve.width (4*d)) → ℤ, (∀ i, (w i).natAbs ≤ N^(100*d)) ∧
      ∃ H : Poly, Curve.overQ (Curve.build w) = F * H ∧ ¬ F ∣ H := by
  obtain ⟨T,s,b⟩ := exists_subset_card_eq (show 4*d^2+1 ≤ S.card from k)
  obtain ⟨J,l,r⟩ := square_detect f.ne_zero deg
  obtain ⟨w,u,v,h,g⟩ := diff_model p n (s.trans a) b J l
  let P := Curve.overQ (Curve.build w)
  have e : P.totalDegree ≤ 4*d := by unfold P; rw [Curve.overQ_build]; exact Curve.build_degree _
  have c : F ∣ P := by
    by_contra nd
    have y := Curve.bezout (z:=fun x : T => Curve.rat x.val) f nd
      (Curve.rat_inj.comp Subtype.val_injective) (fun x => z _ (s x.property))
      (fun x => by unfold P; rw [Curve.rat_eval,v _ x.property,Int.cast_zero])
    rw [Fintype.card_coe,b,deg] at y
    nlinarith only [y,Nat.mul_le_mul_left d e]
  obtain ⟨H,t⟩ := c
  refine ⟨w,g,H,t,?_⟩
  rintro ⟨A,j⟩
  apply build_rat_ne u
  refine r P e ⟨A,by rw [t,j,sq,mul_assoc]⟩ ?_
  intro i hi
  unfold P
  rw [Curve.overQ_build,Curve.build_coeff,h _ hi,Int.cast_zero]

end
end Fifths.Small

/-! ## Size -/

namespace Fifths.Small
open MvPolynomial Finset
noncomputable section

abbrev ZP := Curve.Form ℤ

/-- A coefficient majorant which can be differentiated without expanding products. -/
inductive Size (N : ℕ) : ZP → ℕ → ℕ → Prop
  | scalar (v : ℤ) : Size N (C v) v.natAbs 0
  | variableX (i : Fin 2) : Size N (X i) N 1
  | add {F G b c d} : Size N F b d → Size N G c d → Size N (F+G) (b+c) d
  | mul {F G b c d e} : Size N F b d → Size N G c e → Size N (F*G) (b*c) (d+e)
  | up {F b c d e} : Size N F b d → b ≤ c → d ≤ e → Size N F c e

variable {N b c d e : ℕ} {F G : ZP}

lemma Size.zero (N b d : ℕ) : Size N 0 b d := by
  simpa using (Size.scalar (N:=N) 0).up (show Int.natAbs 0 ≤ b by simp) (Nat.zero_le d)

lemma Size.one (N : ℕ) : Size N 1 1 0 := by simpa using Size.scalar (N:=N) 1

lemma Size.eval_le (s : Size N F b d) {x : Curve.Site} (h : ∀ i, (x i).natAbs ≤ N) :
    (eval x F).natAbs ≤ b := by
  induction s with
  | scalar => simp
  | variableX i => simpa using h i
  | add _ _ f g => rw [map_add]; exact (Int.natAbs_add_le ..).trans (Nat.add_le_add f g)
  | mul _ _ f g => rw [map_mul,Int.natAbs_mul]; exact Nat.mul_le_mul f g
  | up _ v _ ih => exact ih.trans v

lemma Size.deriv (s : Size N F b d) (n : 1 ≤ N) (i : Fin 2) :
    Size N (pderiv i F) (b*d) d := by
  induction s with
  | scalar => rw [pderiv_C]; exact Size.zero ..
  | variableX j =>
    by_cases h : j = i
    · subst j
      rw [pderiv_X_self]
      exact (Size.one N).up (by omega) (by omega)
    · rw [pderiv_X_of_ne h]
      exact Size.zero ..
  | @add F G b c d _ _ f g =>
    rw [map_add,add_mul]
    exact f.add g
  | @mul F G b c d e h k f g =>
    rw [pderiv_mul]
    exact ((f.mul k).add (h.mul g)).up (by exact le_of_eq (by ring)) le_rfl
  | up _ u v ih => exact ih.up (Nat.mul_le_mul u v) v

lemma Size.pow (s : Size N F b d) (k : ℕ) : Size N (F^k) (b^k) (k*d) := by
  induction k with
  | zero => simpa using Size.one N
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.succ_mul]
    exact ih.mul s

lemma Size.neg (s : Size N F b d) : Size N (-F) b d := by
  simpa using (Size.scalar (-1)).mul s

lemma Size.sum {I : Type} (s : Finset I) (P : I → ZP)
    (a : ∀ i ∈ s, Size N (P i) b d) : Size N (∑ i ∈ s, P i) (s.card*b) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Size.zero ..
  | @insert i s h ih =>
    rw [sum_insert h,card_insert_of_not_mem h,Nat.succ_mul,add_comm (_*b)]
    exact (a i (mem_insert_self ..)).add (ih (fun j hj => a j (mem_insert_of_mem hj)))

lemma mon_size (n : 1 ≤ N) {m : Curve.Exp} (h : Curve.wt m ≤ d)
    {v : ℤ} (k : v.natAbs ≤ b) :
    Size N (monomial m v) (b * N^d) d := by
  rw [Curve.mono_formula]
  apply ((Size.scalar v).mul (((Size.variableX 0).pow (m 0)).mul ((Size.variableX 1).pow (m 1)))).up
  · rw [← pow_add]; exact Nat.mul_le_mul k (Nat.pow_le_pow_right n h)
  simpa only [zero_add,mul_one,Curve.wt] using h

end
end Fifths.Small

/-! ## Rated -/

namespace Fifths.Small
open MvPolynomial Finset Jet
noncomputable section

def Rated (N d c : ℕ) (F : ZP) := Size N F (N^(c*d)) (c*d)
variable {N d b c : ℕ} {F G : ZP}

lemma Rated.up (h : Rated N d b F) (n : 1 ≤ N) (v : b ≤ c) : Rated N d c F :=
  Size.up h (Nat.pow_le_pow_right n (Nat.mul_le_mul_right _ v)) (Nat.mul_le_mul_right _ v)

lemma Rated.mul (h : Rated N d b F) (g : Rated N d c G) : Rated N d (b+c) (F*G) := by
  unfold Rated
  rw [add_mul,pow_add]
  exact Size.mul h g

lemma Rated.sub (h : Rated N d b F) (g : Rated N d b G) (n : 2 ≤ N) (p : 1 ≤ d) :
    Rated N d (b+1) (F-G) := by
  rw [sub_eq_add_neg]
  apply (Size.add h (Size.neg g)).up
  · rw [Nat.succ_mul,pow_add,← mul_two]
    exact Nat.mul_le_mul_left _ (n.trans (Nat.le_self_pow (by omega) _))
  rw [Nat.succ_mul]; omega

lemma Rated.deriv (h : Rated N d b F) (n : 2 ≤ N) (i : Fin 2) :
    Rated N d (b+b) (pderiv i F) := by
  apply (Size.deriv h (by omega) i).up
  · rw [add_mul,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left n _))
  rw [add_mul]; omega

lemma build_size (p : 20 < d) (n : 2 ≤ N) {v : Fin (Curve.width (4*d)) → ℤ}
    (b : ∀ i, (v i).natAbs ≤ N^(100*d)) :
    Rated N d 106 (Curve.build v) := by
  apply (Size.sum univ (fun i => monomial (Curve.monId i) (v i))
    (fun i _ => mon_size (by omega : 1 ≤ N) (Curve.monId_le i) (b i))).up
  · rw [card_univ,Fintype.card_fin]
    apply (Nat.mul_le_mul_right _ (width_small p n)).trans
    rw [← pow_add,← pow_add]
    exact le_of_eq (by congr 1; omega)
  omega

variable {a : Axis ℤ}

lemma Rated.tangent (u : Rated N d b a.G) (h : Rated N d b F)
    (n : 2 ≤ N) (p : 1 ≤ d) : Rated N d (b+b+(b+b)+1) (D a F) :=
  ((u.deriv n a.j).mul (h.deriv n a.i)).sub ((u.deriv n a.i).mul (h.deriv n a.j)) n p

lemma Rated.bracket_size (u : Rated N d b a.G) (h : Rated N d b F) (g : Rated N d b G)
    (n : 2 ≤ N) (p : 1 ≤ d) : Rated N d (5*b+2) (bracket a F G) :=
  ((h.mul (tangent u g n p)).sub (g.mul (tangent u h n p)) n p).up (by omega) (by omega)

end
end Fifths.Small

/-! ## TestSize -/

namespace Fifths.Small
open MvPolynomial Finset Jet
noncomputable section

def jetCost : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, b => b + jetCost r (5*b+2)

def obstructionCost (k : ℕ) := 212 + jetCost (Curve.width k) 106

variable {N d k r b : ℕ} {a : Axis ℤ}

lemma test_size (p : 1 ≤ d) (n : 2 ≤ N) (u : Rated N d b a.G)
    (f : Fin r → ZP) (t : ∀ i, Rated N d b (f i)) :
    Rated N d (jetCost r b) (test a r f) := by
  induction r generalizing b with
  | zero => simpa [Rated,jetCost,test] using Size.one N
  | succ r ih =>
    rw [jetCost,test]
    exact (t 0).mul (ih (u.up (by omega) (by omega)) (shrink a f)
      fun i => Rated.bracket_size u (t 0) (t i.succ) n p)

lemma check_size (p : 20 < d) (n : 2 ≤ N) (u : Rated N d 106 a.G) (g : k < d)
    {x : Curve.Site} (h : ∀ i, (x i).natAbs ≤ N) :
    (eval x (checkPoly a k)).natAbs ≤ N^(obstructionCost k*d) := by
  have t (i : Fin (Curve.width k)) : Rated N d 106 (cols k i) := by
    apply (mon_size (by omega : 1 ≤ N) (Curve.monId_le i) (le_refl (Int.natAbs 1))).up
    · simp only [Int.natAbs_one,one_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact Size.eval_le ((u.deriv n a.j).mul (test_size (by omega) n u _ t)) h

end
end Fifths.Small

/-! ## Cert -/

namespace Fifths.Jet
open MvPolynomial Finset Small
noncomputable section

def bad (S : Finset Site) (a : Axis ℤ) (k : ℕ) :=
  S.filter fun x => eval x (checkPoly a k) = 0

structure Model (S : Finset Site) (N d k : ℕ) (a : Axis ℤ) : Prop where
  diff : a.i ≠ a.j
  deg : a.G.totalDegree ≤ 4*d
  zero : ∀ x ∈ S, eval x a.G = 0
  small : ∀ x ∈ S, (eval x (checkPoly a k)).natAbs ≤ N^(obstructionCost k*d)
  exception : (bad S a k).card ≤ except k*d^2

variable {S : Finset Site} {F : Poly} {d N k : ℕ}

lemma model_exists (p : 20 < d) (n : 2 ≤ N) (s : S ⊆ board N) (l : k < d)
    (q : Irreducible F) (deg : F.totalDegree = d) (z : ∀ x ∈ S, eval (Curve.rat x) F = 0)
    (big : except k*d^2 < S.card) : ∃ a : Axis ℤ, Model S N d k a := by
  have h : 4*d^2 < S.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 4 ≤ except k from Nat.le_add_right ..)) big
  obtain ⟨v,b,H,e,r⟩ := low_model p n s h q deg z
  obtain ⟨j,m⟩ := Curve.nonzero_partial (by omega : 0 < F.totalDegree)
  obtain ⟨i,ij⟩ := exists_ne j
  let a : Axis ℤ := ⟨Curve.build v,i,j⟩
  have g : (Curve.overQ a.G).totalDegree ≤ 4*d := by
    change (Curve.overQ (Curve.build v)).totalDegree ≤ _
    rw [Curve.overQ_build]
    exact Curve.build_degree _
  obtain ⟨u,w⟩ := check_ok (a:=a) q ij deg e r m g z big l
  refine ⟨a,ij,Curve.build_degree _,?_,?_,?_⟩
  · intro x hx
    have t : eval (Curve.rat x) (Curve.overQ (Curve.build v)) = 0 := by rw [e,map_mul,z x hx,zero_mul]
    rw [Curve.rat_eval] at t
    exact_mod_cast t
  · intro x hx
    exact check_size p n (build_size p n b) l (fun i => by simpa using in_box s hx i)
  · have c := Curve.bezout (z:=fun x : bad S a k => Curve.rat x.val) q u
      (Curve.rat_inj.comp Subtype.val_injective)
      (fun x => z _ (mem_filter.mp x.property).1)
      (fun x => by rw [Curve.rat_eval,(mem_filter.mp x.property).2,Int.cast_zero])
    rw [Fintype.card_coe,deg] at c
    exact c.trans ((Nat.mul_le_mul_left _ w).trans_eq (by ring))

end
end Fifths.Jet
