import GridDivisors
import CurveAlgebra
import CurveModels
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! ## Orth -/

namespace Fifths
open MvPolynomial Module Finset
noncomputable section

abbrev Poly := Curve.RF
abbrev QSite := Curve.RatSite

variable {I : Type} [Fintype I]

def pair (w : I → ℚ) : (I → ℚ) →ₗ[ℚ] Module.Dual ℚ (I → ℚ) where
  toFun x :=
    { toFun := fun y => ∑ i, w i * x i * y i
      map_add' := by intros; simp [mul_add,sum_add_distrib]
      map_smul' := by
        intro c y
        simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  map_add' := by
    intro x y
    ext z
    simp [mul_add,add_mul,sum_add_distrib]
  map_smul' := by
    intro c x
    ext z
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,LinearMap.smul_apply,
      LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma pair_inj {w : I → ℚ} (h : ∀ i, w i ≠ 0) : Function.Injective (pair w) := by
  classical
  intro x y e
  funext i
  have v := LinearMap.congr_fun e (Pi.single i 1)
  change (∑ j, w j * x j * ((Pi.single i 1 : I → ℚ) j)) =
    ∑ j, w j * y j * ((Pi.single i 1 : I → ℚ) j) at v
  apply mul_left_cancel₀ (h i)
  simpa [Pi.single_apply] using v

lemma half_rank {w : I → ℚ} (h : ∀ i, w i ≠ 0) (U : Submodule ℚ (I → ℚ))
    (ort : ∀ x ∈ U, ∀ y ∈ U, ∑ i, w i * x i * y i = 0) :
    2 * finrank ℚ U ≤ Fintype.card I := by
  let L : U →ₗ[ℚ] U.dualAnnihilator := ((pair w).comp U.subtype).codRestrict _
    (fun x => (Submodule.mem_dualAnnihilator _).mpr (ort _ x.property))
  have t : Function.Injective L := fun x y e => Subtype.ext (pair_inj h (congrArg Subtype.val e))
  have v := LinearMap.finrank_le_finrank_of_injective t
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [finrank_pi] at e
  omega

lemma dual_repr [DecidableEq I] (L : Module.Dual ℚ (I → ℚ)) (x : I → ℚ) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  have e : ∑ i, x i • (Pi.single i (1:ℚ) : I → ℚ) = x := by
    ext j
    simp [sum_apply,Pi.single_apply]
  conv_lhs => rw [← e,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

end
end Fifths

/-! ## Rank -/

namespace Fifths
open MvPolynomial Module Finset
noncomputable section

variable {I : Type} [Fintype I] {z : I → QSite} {Q : Poly} {s : ℕ}

def erank (z : I → QSite) (s : ℕ) := finrank ℚ (LinearMap.range (Curve.evaluate z s))

def OnlyMult (z : I → QSite) (Q : Poly) (s : ℕ) :=
  ∀ G : Poly, G.totalDegree ≤ s → (∀ i, eval (z i) G = 0) → Q ∣ G

def times (Q : Poly) (s : ℕ) : Curve.Space s →ₗ[ℚ] Curve.Space (Q.totalDegree+s) where
  toFun G := Curve.pack (Q*G.val)
    ((totalDegree_mul _ _).trans (Nat.add_le_add_left (Curve.bound_space G) _))
  map_add' _ _ := by apply Subtype.ext; simp [Curve.pack,mul_add]
  map_smul' _ _ := by apply Subtype.ext; simp [Curve.pack,MvPolynomial.smul_eq_C_mul]; ring

omit [Fintype I] in
lemma only_rank (q : Q ≠ 0) (b : Q.totalDegree ≤ s+1) (h : OnlyMult z Q s) :
    Q.totalDegree * (2*(s+1)+1) ≤ 2*erank z s + Q.totalDegree^2 := by
  have r := LinearMap.finrank_range_add_finrank_ker (Curve.evaluate z s)
  change erank z s + _ = _ at r
  have c := Curve.dim_space s
  have f (G : Curve.Space s) (m : G ∈ LinearMap.ker (Curve.evaluate z s)) :
      Q ∣ G.val := h _ (Curve.bound_space G) fun i => congrFun (LinearMap.mem_ker.mp m) i
  rcases lt_or_eq_of_le b with v|v
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ v)
    have u : LinearMap.ker (Curve.evaluate z (Q.totalDegree+t)) ≤ LinearMap.range (times Q t) := by
      intro G m
      obtain ⟨W,e⟩ := f G m
      have a : W.totalDegree ≤ t := by
        by_cases w : W = 0
        · simp [w]
        have g := Curve.bound_space G
        rw [e,Curve.degree_prod q w] at g
        omega
      exact LinearMap.mem_range.mpr ⟨Curve.pack W a,Subtype.ext e.symm⟩
    have w := (Submodule.finrank_mono u).trans (LinearMap.finrank_range_le _)
    nlinarith only [r,c,w,Curve.dim_space t]
  · have k : LinearMap.ker (Curve.evaluate z s) = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro G m
      obtain ⟨W,e⟩ := f G (LinearMap.mem_ker.mpr m)
      by_cases w : W = 0
      · apply Subtype.ext
        rw [e,w,mul_zero]
        rfl
      have g := Curve.bound_space G
      rw [e,Curve.degree_prod q w] at g
      omega
    rw [k,finrank_bot] at r
    rw [v]
    nlinarith only [r,c]

end
end Fifths

/-! ## Prop -/

namespace Fifths
open MvPolynomial Module Finset
noncomputable section

variable {I : Type} [Fintype I] {z : I → QSite} {Q : Poly} {s U : ℕ}

omit [Fintype I] in
lemma rank_gt (q : Q ≠ 0) (b : Q.totalDegree ≤ s+1) (a : 0 < Q.totalDegree)
    (h : OnlyMult z Q s) :
    Q.totalDegree*(s+1) < 2 * erank z s := by
  have v := only_rank q b h
  nlinarith only [v,a,Nat.mul_le_mul_left Q.totalDegree b]

lemma next_mult (q : Irreducible Q) (a : 0 < Q.totalDegree) (inj : Function.Injective z)
    (zero : ∀ i, eval (z i) Q = 0) (b : Q.totalDegree ≤ s+1)
    (r : 2*erank z s ≤ Fintype.card I) (h : OnlyMult z Q s) : OnlyMult z Q (s+1) := by
  intro G d g
  by_contra e
  exact (not_lt_of_ge ((Curve.bezout q e inj zero g).trans
    (Nat.mul_le_mul_left _ d))) ((rank_gt q.ne_zero b a h).trans_le r)

theorem propagate (q : Irreducible Q) (a : 0 < Q.totalDegree) (inj : Function.Injective z)
    (zero : ∀ i, eval (z i) Q = 0) (b : Q.totalDegree ≤ U+1)
    (r : ∀ t ≤ U, 2*erank z t ≤ Fintype.card I)
    (h : OnlyMult z Q (Q.totalDegree-1)) : Q.totalDegree*U < Fintype.card I := by
  have w (t : ℕ) (l : Q.totalDegree-1 ≤ t) (u : t ≤ U) : OnlyMult z Q t := by
    induction t, l using Nat.le_induction with
    | base => exact h
    | succ t ht ih =>
      have v := Nat.le_of_succ_le u
      exact next_mult q a inj zero (by omega) (r t v) (ih v)
  exact (Nat.mul_le_mul_left Q.totalDegree (Nat.le_succ U)).trans_lt
    ((rank_gt q.ne_zero b a (w _ (by omega) le_rfl)).trans_le (r U le_rfl))

end
end Fifths

/-! ## Min -/

namespace Fifths
open MvPolynomial Module Finset
noncomputable section

variable {I : Type} [Fintype I] {U : ℕ} {z : I → QSite}

lemma vanishing (z : I → QSite) (b : Fintype.card I ≤ U^2) :
    ∃ F : Poly, F ≠ 0 ∧ (∀ i, eval (z i) F = 0) ∧ F.totalDegree ≤ 2*U := by
  have v : finrank ℚ (I → ℚ) < finrank ℚ (Curve.Space (2*U)) := by
    rw [finrank_pi]
    nlinarith only [b,Curve.dim_space (2*U),Nat.zero_le U,Nat.zero_le (U^2)]
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f:=Curve.evaluate z (2*U)) v
  rw [Ne,LinearMap.ker_eq_bot'] at h
  push_neg at h
  obtain ⟨F,e,u⟩ := h
  exact ⟨F.val,fun a => u (Subtype.ext a),fun i => congrFun e i,Curve.bound_space F⟩

lemma least_poly (z : I → QSite) (b : Fintype.card I ≤ U^2) :
    ∃ F : Poly, F ≠ 0 ∧ (∀ i, eval (z i) F = 0) ∧ F.totalDegree ≤ 2*U ∧
      ∀ G : Poly, G ≠ 0 → (∀ i, eval (z i) G = 0) → F.totalDegree ≤ G.totalDegree := by
  classical
  let p (t : ℕ) := ∃ F : Poly, F ≠ 0 ∧ (∀ i, eval (z i) F = 0) ∧ F.totalDegree ≤ t
  have h : ∃ t, p t := ⟨_,vanishing z b⟩
  obtain ⟨F,f,v,l⟩ := Nat.find_spec h
  exact ⟨F,f,v,l.trans (Nat.find_min' h (vanishing z b)),fun G g w =>
    l.trans (Nat.find_min' h ⟨G,g,w,le_rfl⟩)⟩

lemma factor_poly {F : Poly} {x : QSite} (f : F ≠ 0) (e : eval x F = 0) :
    ∃ Q R : Poly, Irreducible Q ∧ 0 < Q.totalDegree ∧ R ≠ 0 ∧ F = Q * R := by
  have u : ¬ IsUnit F := fun t => (t.map (eval x)).ne_zero e
  obtain ⟨Q,q,R,r⟩ := WfDvdMonoid.exists_irreducible_factor u f
  refine ⟨Q,R,q,?_,fun a => f (by rw [r,a,mul_zero]),r⟩
  by_contra! a
  have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero a)
  have t : coeff 0 Q ≠ 0 := fun k => q.ne_zero (eq.trans (by rw [k,map_zero]))
  exact q.not_isUnit (eq.symm ▸ ((isUnit_iff_ne_zero.mpr t).map C))

end
end Fifths

/-! ## Witness -/

namespace Fifths
open MvPolynomial Module Finset
noncomputable section

variable {I : Type} [Fintype I] {U : ℕ} {z : I → QSite} {w : I → ℚ}

def Light (z : I → QSite) (U : ℕ) :=
  ∀ Q : Poly, Irreducible Q → ∀ Y : Finset I, (∀ i ∈ Y, eval (z i) Q = 0) →
    Y.card ≤ Q.totalDegree * U

def Relation (z : I → QSite) (w : I → ℚ) (D : ℕ) :=
  ∀ G : Poly, G.totalDegree ≤ D → ∑ i, w i * eval (z i) G = 0

def active (z : I → QSite) (w : I → ℚ) (R : Poly) :=
  (univ.filter fun i => w i ≠ 0).filter fun i => eval (z i) R ≠ 0

lemma active_mem {R : Poly} {i : I} :
    i ∈ active z w R ↔ w i ≠ 0 ∧ eval (z i) R ≠ 0 := by simp [active]

lemma active_rank (r : Relation z w (6*U)) {R : Poly} (d : R.totalDegree ≤ 2*U)
    {t : ℕ} (ht : t ≤ 2*U) :
    2 * erank (fun i : active z w R => z i) t ≤ Fintype.card (active z w R) := by
  let Y := active z w R
  let v (i : Y) := w i * eval (z i) R
  have h (i : Y) : v i ≠ 0 :=
    mul_ne_zero (active_mem.mp i.property).1 (active_mem.mp i.property).2
  apply half_rank h
  intro x hx y hy
  obtain ⟨A,rfl⟩ := LinearMap.mem_range.mp hx
  obtain ⟨B,rfl⟩ := LinearMap.mem_range.mp hy
  let f (i : I) := w i * eval (z i) (R * A.val * B.val)
  have a : ∑ i ∈ Y, f i = 0 := by
    apply Eq.trans _ (r (R * A.val * B.val) (by
      apply (totalDegree_mul ..).trans
      have := totalDegree_mul R A.val
      have := Curve.bound_space A
      have := Curve.bound_space B
      omega))
    apply sum_subset (subset_univ _)
    intro i _ hi
    rw [show Y = active z w R from rfl,active_mem] at hi
    unfold f
    by_cases j : w i = 0
    · rw [j,zero_mul]
    have e : eval (z i) R = 0 := not_ne_iff.mp fun b => hi ⟨j,b⟩
    simp [e]
  rw [← sum_attach] at a
  refine Eq.trans ?_ a
  apply sum_congr rfl
  intro i _
  change v i * eval (z i) A.val * eval (z i) B.val = f i
  simp only [f,v,map_mul,mul_assoc]

end
end Fifths

/-! ## Interp -/

namespace Fifths
open MvPolynomial Module Finset
noncomputable section

variable {I : Type} [Fintype I] {U : ℕ} {z : I → QSite} {w : I → ℚ}

theorem relation_zero (b : Fintype.card I ≤ U^2) (l : Light z U)
    (inj : Function.Injective z) (r : Relation z w (6*U)) : w = 0 := by
  classical
  by_contra e
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  let W := univ.filter fun j => w j ≠ 0
  have hi' : i ∈ W := mem_filter.mpr ⟨mem_univ _,hi⟩
  have bw : Fintype.card W ≤ U^2 := by simpa using (card_le_univ W).trans b
  obtain ⟨F,f,v,d,m⟩ := least_poly (fun j : W => z j) bw
  obtain ⟨Q,R,q,a,g,rfl⟩ := factor_poly f (v ⟨i,hi'⟩)
  rw [Curve.degree_prod q.ne_zero g] at d
  let Y := active z w R
  have zq (j : Y) : eval (z j) Q = 0 := by
    have t := v ⟨j,(mem_filter.mp j.property).1⟩
    rw [map_mul] at t
    exact (mul_eq_zero.mp t).resolve_right (active_mem.mp j.property).2
  have only : OnlyMult (fun j : Y => z j) Q (Q.totalDegree-1) := by
    intro G dg vg
    by_contra nd
    have ng : G ≠ 0 := fun h => nd (h.symm ▸ dvd_zero _)
    have t : ∀ j : W, eval (z j) (G*R) = 0 := by
      intro j
      rw [map_mul]
      by_cases h : eval (z j) R = 0
      · exact mul_eq_zero_of_right _ h
      exact mul_eq_zero_of_left (vg ⟨j,mem_filter.mpr ⟨j.property,h⟩⟩) _
    have c := m _ (mul_ne_zero ng g) t
    rw [Curve.degree_prod q.ne_zero g,Curve.degree_prod ng g] at c
    omega
  have c := propagate (U:=2*U) (z:=fun j : Y => z j) q a
    (inj.comp Subtype.val_injective) zq (by omega) (fun _ h => active_rank r (by omega) h) only
  rw [Fintype.card_coe] at c
  exact (not_le.mpr c) ((l Q q Y fun j hj => zq ⟨j,hj⟩).trans (Nat.mul_le_mul_left _ (by omega)))

/-- Low-degree interpolation via rational Bézout and duality. -/
theorem interpolate (b : Fintype.card I ≤ U^2) (l : Light z U)
    (inj : Function.Injective z) :
    Function.Surjective (Curve.evaluate z (6*U)) := by
  classical
  rw [← LinearMap.dualMap_injective_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro L h
  let w (i : I) := L (Pi.single i 1)
  have r : Relation z w (6*U) := by
    intro G d
    let P := Curve.pack G d
    have e : L (Curve.evaluate z (6*U) P) = 0 := LinearMap.congr_fun h P
    rw [dual_repr] at e
    exact e
  have v := relation_zero b l inj r
  apply LinearMap.ext
  intro x
  rw [dual_repr]
  change ∑ i, w i * x i = 0
  simp [v]

end
end Fifths

/-! ## Root -/

namespace Fifths
open MvPolynomial Module Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {z : I → Site} {D : ℕ}

def codeAt (i : Fin (Curve.width D)) : Code := ((0,0), Curve.monId i 0, Curve.monId i 1)

lemma root_entry (x : Site) (i : Fin (Curve.width D)) :
    entry 1 (codeAt i) x = Curve.cloud D x i := by
  simp [entry,res,mono,reduce,codeAt,Curve.cloud]

lemma det_rat_sum {α : Type} [Fintype α] (g : I → α → I → ℚ) :
    (Matrix.of fun i j => ∑ t, g i t j).det =
      ∑ a : I → α, (Matrix.of fun i j => g i (a i) j).det := by
  have e := (Matrix.detRowAlternating (n:=I) (R:=ℚ)).toMultilinearMap.map_sum
    (α:=fun _ => α) g
  simp only [← sum_apply]
  exact e

lemma basis_witness (h : Function.Surjective (Curve.evaluate (fun i => Curve.rat (z i)) D)) :
    ∃ a, (mat z 1 a).det ≠ 0 ∧ wt a ≤ Fintype.card I * D := by
  choose P e using fun i : I => h (Pi.single i 1)
  let v (i : I) (b : Fin (Curve.width D)) := coeff (Curve.monId b) (P i).val
  let g (i : I) (b : Fin (Curve.width D)) (j : I) :=
    v i b * (entry 1 (codeAt b) (z j):ℚ)
  have m : Matrix.of (fun i j => ∑ b, g i b j) = (1 : Matrix I I ℚ) := by
    ext i j
    have u : eval (Curve.rat (z j)) (P i).val = (Pi.single i 1 : I → ℚ) j := congrFun (e i) j
    have a : Curve.build (v i) = (P i).val := Curve.build_exact _ (Curve.bound_space _)
    rw [← a,Curve.build_eval] at u
    simp only [g,root_entry,Curve.cloud,Int.cast_mul,Int.cast_pow,Matrix.of_apply,Matrix.one_apply]
    simp only [Curve.rat,Pi.single_apply,eq_comm (a:=j) (b:=i)] at u
    exact Eq.trans (sum_congr rfl fun _ _ => mul_comm ..) u
  have hdet := congrArg Matrix.det m
  rw [det_rat_sum,Matrix.det_one] at hdet
  obtain ⟨a,_,ne⟩ := exists_ne_zero_of_sum_ne_zero (hdet.trans_ne one_ne_zero)
  let b : I → Code := fun i => codeAt (a i)
  refine ⟨b,?_,?_⟩
  · intro t
    let M := (Int.castRingHom ℚ).mapMatrix (mat z 1 b)
    have c : M.det = 0 := by unfold M; rw [← RingHom.map_det,t,map_zero]
    have eq : Matrix.of (fun i j => g i (a i) j) =
        Matrix.of fun i j => v i (a i) * M i j := rfl
    rw [eq,Matrix.det_mul_column,c,mul_zero] at ne
    exact ne rfl
  · exact (sum_le_sum (s:=univ) (f:=fun i => deg (b i).2) (g:=fun _ => D)
      (fun i _ => Curve.monId_le (a i))).trans (by simp)

lemma full_of_inj (inj : Function.Injective z) : Full z 1 := by
  obtain ⟨a,e,_⟩ := basis_witness (z:=z)
    (Curve.evaluate_surjective (Curve.rat_inj.comp inj) le_rfl)
  exact ⟨_,a,e,rfl⟩

lemma light_weight (inj : Function.Injective z) {U : ℕ} (b : Fintype.card I ≤ U^2)
    (h : Light (fun i => Curve.rat (z i)) U) :
    weight z 1 ≤ Fintype.card I * (6*U) := by
  obtain ⟨a,e,l⟩ := basis_witness (z:=z) (interpolate b h (Curve.rat_inj.comp inj))
  exact (weight_le e).trans l

end
end Fifths

/-! ## Light -/

namespace Fifths
open MvPolynomial Finset
noncomputable section

def traceOn (S : Finset Site) (Q : Poly) := S.filter fun x => eval (Curve.rat x) Q = 0

def Sparse (S : Finset Site) (U : ℕ) :=
  ∀ Q : Poly, Irreducible Q → (traceOn S Q).card ≤ Q.totalDegree * U

variable {S : Finset Site} {U L R N l P : ℕ}

lemma sparse_light (s : Sparse S U) :
    Light (fun i => Curve.rat (sites S i)) U := by
  intro Q q Y v
  apply le_trans _ (s _ q)
  exact card_le_card_of_injOn (sites S) (fun i hi => mem_filter.mpr ⟨i.property,v i hi⟩)
    Subtype.val_injective.injOn

lemma finite_sieve (n : 1 ≤ N) (u : N ≤ 2^l) (b : 1 < P) (s : S ⊆ board N) :
    (sieveCost S N:ℝ) ≤ 4 * overhead N P l * weight (sites S) 1 :=
  first_sieve n u b s (full_of_inj Subtype.val_injective)

lemma overhead_nn (N P l : ℕ) : 0 ≤ overhead N P l := by unfold overhead; positivity

theorem sparse_sieve (n : 1 ≤ N) (u : N ≤ 2^l) (b : 1 < P) (s : S ⊆ board N)
    (h : S.card ≤ U^2) (r : Sparse S U) :
    (sieveCost S N:ℝ) ≤ 24 * overhead N P l * U * S.card := by
  have a : Fintype.card S ≤ U^2 := by simpa
  have e := light_weight Subtype.val_injective a (sparse_light r)
  rw [Fintype.card_coe] at e
  exact (finite_sieve n u b s).trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e)
    (mul_nonneg (by norm_num) (overhead_nn ..))).trans_eq (by push_cast; ring))

lemma sparse_terminal (n : 1 ≤ N) (u : N ≤ 2^l) (b : 1 < P) (s : S ⊆ board N)
    (h : S.card ≤ R^4) (c : R^2 ≤ U)
    (t : 24 * overhead N P l * U ≤ (L:ℝ)^2 * R^2)
    (r : Sparse S U) : sieveCost S N ≤ L^2 * R^6 := by
  have a : S.card ≤ U^2 := h.trans (by rw [show 4 = 2*2 from rfl,pow_mul]; gcongr)
  have v := (sparse_sieve n u b s a r).trans
    (mul_le_mul t (Nat.cast_le.mpr h) (Nat.cast_nonneg _) (by positivity))
  rw [Nat.cast_pow] at v
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply v.trans
  push_cast
  exact le_of_eq (by ring)

end
end Fifths

/-! ## Prune -/

namespace Fifths
open MvPolynomial Finset
noncomputable section

def Removable (S : Finset Site) (U L : ℕ) : Prop :=
  ∀ Q : Poly, Irreducible Q → Q.totalDegree * U < (traceOn S Q).card →
    Bridges (S \ traceOn S Q) (traceOn S Q) L ∧ Internal (traceOn S Q) L

variable {S : Finset Site} {U L W R N m : ℕ}

lemma trace_pos {Q : Poly} (q : Irreducible Q) (h : 0 < (traceOn S Q).card) :
    0 < Q.totalDegree := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  have v := (mem_filter.mp hx).2
  by_contra! a
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero a)
  rw [e,eval_C] at v
  exact q.ne_zero (e.trans (by rw [v,map_zero]))

lemma prune (r : ∀ X ⊆ S, Removable X U L)
    (s : ∀ X ⊆ S, Sparse X U → sieveCost X N ≤ W)
    (b : S.card ≤ m * U) : ∃ i ≤ m, Pieces N L W i S := by
  classical
  induction m generalizing S with
  | zero =>
    have e : S = ∅ := card_eq_zero.mp (by simpa using b)
    exact ⟨0,le_rfl,.done (s _ (by rfl) fun _ _ => by simp [e,traceOn])⟩
  | succ m ih =>
    by_cases a : Sparse S U
    · exact ⟨0,Nat.zero_le _,.done (s _ (by rfl) a)⟩
    unfold Sparse at a
    push_neg at a
    obtain ⟨Q,q,v⟩ := a
    have p := trace_pos q ((Nat.zero_le _).trans_lt v)
    let V := traceOn S Q
    have c : V ⊆ S := filter_subset ..
    have w : U ≤ V.card := (Nat.le_mul_of_pos_left U p).trans v.le
    have k : (S \ V).card ≤ m * U := by
      rw [Nat.succ_mul] at b
      have := card_sdiff_add_card_eq_card c
      omega
    obtain ⟨i,u,g⟩ := ih (S:=S \ V) (fun X e => r X (e.trans sdiff_subset))
      (fun X e => s X (e.trans sdiff_subset)) k
    obtain ⟨d,f⟩ := r S (by rfl) Q q v
    exact ⟨i+1,Nat.succ_le_succ u,.take c d f g⟩

structure Scale (N R L U : ℕ) : Prop where
  board_pos : 1 ≤ N
  rad_pos : 1 ≤ R
  cost_pos : 1 ≤ L
  rad_le : R^2 ≤ U
  cut : ∃ P l : ℕ, 1 < P ∧ N ≤ 2^l ∧ overhead N P l ≤ L ∧
    24 * overhead N P l * U ≤ (L:ℝ)^2 * R^2

theorem peel_all (sc : Scale N R L U) (b : S.card ≤ R^4) (a : S ⊆ board N)
    (r : ∀ X ⊆ S, Removable X U L) :
    ∃ i ≤ R^2, Pieces N L (L^2 * R^6) i S := by
  obtain ⟨P,l,p,n,_,u⟩ := sc.cut
  exact prune r (fun X h => sparse_terminal sc.board_pos n p (h.trans a)
    ((card_le_card h).trans b) sc.rad_le u) (b.trans (by
      rw [show 4 = 2+2 from rfl,pow_add]
      exact Nat.mul_le_mul_left _ sc.rad_le))

theorem short_of_remove (sc : Scale N R L U) (b : S.card ≤ R^4) (a : S ⊆ board N)
    (c : Cap S) (r : ∀ X ⊆ S, Removable X U L) {H : ℕ} (hp : 0 < H) :
    (arcs S H).card ≤ 4644 * L^2 * R^5 * H := by
  obtain ⟨_,i,g⟩ := peel_all sc b a r
  obtain ⟨_,_,p,n,k,_⟩ := sc.cut
  exact merge_normalized g c (divisor_board n p a k) (board_gcd a) sc.cost_pos sc.rad_pos
    i b le_rfl hp

end
end Fifths
