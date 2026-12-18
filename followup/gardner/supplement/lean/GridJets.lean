import CurveAlgebra

/-! ## Jet -/

namespace Fifths.Jet
open MvPolynomial
noncomputable section

abbrev Form (R : Type) [CommSemiring R] := Curve.Form R

variable {R : Type} [CommRing R] {G A B : Form R} {i j : Fin 2}

def tang (G : Form R) (i j : Fin 2) (A : Form R) :=
  pderiv j G * pderiv i A - pderiv i G * pderiv j A

@[simp] lemma tang_add (A B : Form R) :
    tang G i j (A+B) = tang G i j A + tang G i j B := by
  simp only [tang,map_add]
  ring

@[simp] lemma tang_sub (A B : Form R) :
    tang G i j (A-B) = tang G i j A - tang G i j B := by
  simp only [tang,map_sub]
  ring

@[simp] lemma tang_zero : tang G i j 0 = 0 := by simp [tang]

@[simp] lemma tang_C (c : R) : tang G i j (C c) = 0 := by simp [tang]

@[simp] lemma tang_self : tang G i j G = 0 := by unfold tang; ring

lemma tang_mul (A B : Form R) :
    tang G i j (A*B) = tang G i j A * B + A * tang G i j B := by
  simp only [tang,pderiv_mul]
  ring

@[simp] lemma tang_C_mul (c : R) (A : Form R) :
    tang G i j (C c * A) = C c * tang G i j A := by simp [tang_mul]

lemma tang_X (ij : i ≠ j) : tang G i j (X i) = pderiv j G := by
  simp [tang,pderiv_X_of_ne ij]

structure Axis (R : Type) [CommRing R] where
  G : Form R
  i : Fin 2
  j : Fin 2

def D (a : Axis R) := tang a.G a.i a.j
def atD (a : Axis R) (x : Fin 2 → R) (n : ℕ) (A : Form R) :=
  eval x ((D a)^[n] A)

variable {a : Axis R} {x : Fin 2 → R} {p : R} {n : ℕ}

@[simp] lemma at_zero (a : Axis R) (x : Fin 2 → R) (A : Form R) :
    atD a x 0 A = eval x A := rfl

lemma at_succ (a : Axis R) (x : Fin 2 → R) (n : ℕ) (A : Form R) :
    atD a x (n+1) A = atD a x n (D a A) := by rw [atD,Function.iterate_succ_apply]; rfl

@[simp] lemma at_add (A B : Form R) :
    atD a x n (A+B) = atD a x n A + atD a x n B := by
  induction n generalizing A B with
  | zero => simp
  | succ n ih => rw [at_succ,at_succ,at_succ,show D a (A+B) = D a A + D a B from tang_add A B,ih]

@[simp] lemma at_C_mul (c : R) (A : Form R) :
    atD a x n (C c * A) = c * atD a x n A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih => rw [at_succ,at_succ,show D a (C c * A) = C c * D a A from tang_C_mul c A,ih]

def Van (a : Axis R) (x : Fin 2 → R) (p : R) (n : ℕ) (A : Form R) : Prop :=
  ∀ k < n, p ∣ atD a x k A

lemma Van.low (v : Van a x p (n+1) A) : Van a x p n A :=
  fun k h => v k (by omega)

lemma vstep : Van a x p (n+1) A ↔ p ∣ eval x A ∧ Van a x p n (D a A) := by
  constructor
  · exact fun h => ⟨h 0 (by omega),fun k u => by rw [← at_succ]; exact h _ (by omega)⟩
  rintro ⟨h,r⟩ (_|k) u
  · exact h
  rw [at_succ]
  exact r k (by omega)

lemma Van.add (f : Van a x p n A) (g : Van a x p n B) : Van a x p n (A+B) := by
  intro k h
  rw [at_add]
  exact dvd_add (f _ h) (g _ h)

lemma Van.neg (f : Van a x p n A) : Van a x p n (-A) := by
  intro k h
  rw [show -A = C (-1: R) * A by simp,at_C_mul]
  exact dvd_mul_of_dvd_right (f _ h) _

lemma Van.sub (f : Van a x p n A) (g : Van a x p n B) : Van a x p n (A-B) := by
  rw [sub_eq_add_neg]; exact f.add g.neg

lemma Van.mul (f : Van a x p n A) (B : Form R) : Van a x p n (A*B) := by
  induction n generalizing A B with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    obtain ⟨g,h⟩ := vstep.mp f
    refine vstep.mpr ⟨by rw [map_mul]; exact dvd_mul_of_dvd_left g _,?_⟩
    rw [show D a (A*B) = D a A * B + A * D a B from tang_mul A B]
    exact (ih h _).add (ih f.low _)

lemma Van.left (f : Van a x p n A) (B : Form R) : Van a x p n (B*A) := by
  rw [mul_comm]; exact f.mul _

lemma zero_van : Van a x p n 0 := by
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [vstep,show D a 0 = 0 from tang_zero]
    exact ⟨by simp,ih⟩

end
end Fifths.Jet

/-! ## Orders -/

namespace Fifths.Jet
open MvPolynomial Finset
noncomputable section

variable {R : Type} [CommRing R] {A B : Form R}
    {a : Axis R} {x : Fin 2 → R} {p : R} {n : ℕ}

lemma Van.bump (b : p ∣ eval x B) (u : Van a x p n A) :
    Van a x p (n+1) (B*A) := by
  induction n generalizing A with
  | zero =>
    rw [vstep,map_mul]
    exact ⟨dvd_mul_of_dvd_left b _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    refine vstep.mpr ⟨by rw [map_mul]; exact dvd_mul_of_dvd_left b _,?_⟩
    rw [show D a (B*A) = D a B*A + B*D a A from tang_mul _ _]
    exact (u.left _).add (ih (vstep.mp u).2)

lemma Van.cancel (h : ∀ z : R, p ∣ eval x B * z → p ∣ z)
    (u : Van a x p n (B*A)) : Van a x p n A := by
  induction n generalizing A with
  | zero => exact fun _ e => (Nat.not_lt_zero _ e).elim
  | succ n ih =>
    obtain ⟨e,k⟩ := vstep.mp u
    rw [map_mul] at e
    refine vstep.mpr ⟨h _ e,ih ?_⟩
    rw [show D a (B*A) = D a B*A + B*D a A from tang_mul _ _] at k
    simpa only [add_sub_cancel_left] using k.sub ((ih u.low).left (D a B))

lemma Van.lead (u : Van a x 0 n A) (B : Form R) :
    atD a x n (B*A) = eval x B * atD a x n A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [at_succ,at_succ,show D a (B*A) = D a B*A + B*D a A from tang_mul _ _,at_add]
    rw [zero_dvd_iff.mp ((u.left (D a B)) n (by omega)),zero_add,ih (vstep.mp u).2]

lemma Van.next (u : Van a x 0 n A) (b : eval x B = 0) :
    atD a x (n+1) (B*A) = (n+1:R) * eval x (D a B) * atD a x n A := by
  induction n generalizing A with
  | zero =>
    rw [at_succ,show D a (B*A) = D a B*A + B*D a A from tang_mul _ _]
    simp [b]
  | succ n ih =>
    rw [at_succ,show D a (B*A) = D a B*A + B*D a A from tang_mul _ _,at_add,
      u.lead,ih (vstep.mp u).2,at_succ _ _ n A,Nat.cast_succ]
    ring

lemma powers (a : Axis R) (b : eval x B = 0) (n : ℕ) :
    Van a x 0 n (B^n) ∧ atD a x n (B^n) = n.factorial * (eval x (D a B))^n := by
  induction n with
  | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,by simp⟩
  | succ n ih =>
    rw [pow_succ' B]
    exact ⟨ih.1.bump (zero_dvd_iff.mpr b), by
      rw [ih.1.next b,ih.2,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]; ring⟩

lemma van_curve (h : eval x a.G = 0) (p : R) (n : ℕ) : Van a x p n a.G := by
  cases n with
  | zero => exact fun _ e => (Nat.not_lt_zero _ e).elim
  | succ n =>
    rw [vstep,show D a a.G = 0 from tang_self,h]
    exact ⟨dvd_zero _,zero_van⟩

end
end Fifths.Jet

/-! ## JetRank -/

namespace Fifths.Jet
open MvPolynomial Finset Module
noncomputable section

variable {a : Axis ℚ} {x : Curve.RatSite} {t m : ℕ}

def jets (a : Axis ℚ) (x : Curve.RatSite) (t m : ℕ) :
    Curve.Space m →ₗ[ℚ] (Fin t → ℚ) where
  toFun P i := atD a x i P.val
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp [MvPolynomial.smul_eq_C_mul]

lemma jet_polynomial (p : a.i ≠ a.j) (u : eval x (pderiv a.j a.G) ≠ 0)
    (v : ℕ → ℚ) (t : ℕ) :
    ∃ P : Curve.RF, P.totalDegree ≤ t ∧ ∀ i < t, atD a x i P = v i := by
  induction t with
  | zero => exact ⟨0,by simp,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨P,h,r⟩ := ih
    let B : Curve.RF := X a.i - C (x a.i)
    have b : eval x B = 0 := by simp [B]
    have e : eval x (D a B) ≠ 0 := by simpa [D,B,tang_X p] using u
    obtain ⟨s,l⟩ := powers a b n
    have k : atD a x n (B^n) ≠ 0 := by
      rw [l]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne') (pow_ne_zero _ e)
    let c := (v n - atD a x n P) / atD a x n (B^n)
    refine ⟨P+C c*B^n,?_,?_⟩
    · apply (totalDegree_add _ _).trans
      refine max_le (by omega) ((totalDegree_mul _ _).trans ?_)
      rw [totalDegree_C,zero_add]
      have t : B.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
      exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left n t).trans (by omega))
    intro i hi
    rw [at_add,at_C_mul]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl
    · rw [zero_dvd_iff.mp (s i a),mul_zero,add_zero,r i a]
    · unfold c
      rw [div_mul_cancel₀ _ k]
      ring

lemma jet_rank (p : a.i ≠ a.j) (u : eval x (pderiv a.j a.G) ≠ 0) (h : t ≤ m) :
    t + finrank ℚ (LinearMap.ker (jets a x t m)) = finrank ℚ (Curve.Space m) := by
  have surj : Function.Surjective (jets a x t m) := by
    intro v
    let f (i : ℕ) := if a : i < t then v ⟨i,a⟩ else 0
    obtain ⟨P,b,w⟩ := jet_polynomial p u f t
    refine ⟨Curve.pack P (b.trans h),funext fun i => ?_⟩
    exact (w i i.isLt).trans (by simp [f])
  have e := LinearMap.finrank_range_add_finrank_ker (jets a x t m)
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_pi,Fintype.card_fin] at e
  exact e

end
end Fifths.Jet

/-! ## Stable -/

namespace Fifths.Jet
open MvPolynomial Module
noncomputable section

variable {a : Axis ℚ} {x : Curve.RatSite} {F G H : Curve.RF}

lemma van_multiple (b : F ∣ G) (v : Van a x 0 n F) : Van a x 0 n G := by
  obtain ⟨W,rfl⟩ := b
  exact v.mul _

lemma high_contact (p : a.i ≠ a.j) (u : eval x (pderiv a.j a.G) ≠ 0)
    (f : Irreducible F) (e : ∀ n, Van a x 0 n F) (g : ∀ n, Van a x 0 n G) : F ∣ G := by
  by_contra nd
  let t := F.totalDegree*G.totalDegree+1
  have i : LinearMap.range (Curve.combine F G t) ≤
      LinearMap.ker (jets a x t (Curve.level F G t)) := by
    intro y hy
    obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hy
    apply LinearMap.mem_ker.mpr
    funext k
    exact zero_dvd_iff.mp (((e t).mul v.1.val).add ((g t).mul v.2.val) _ k.isLt)
  have c := Curve.relation_rank f nd t
  have d := Submodule.finrank_mono i
  have r := jet_rank p u (show t ≤ Curve.level F G t from Nat.le_add_left ..)
  have l : t ≤ F.totalDegree*G.totalDegree := by
    apply Curve.hilbert_count
    unfold Curve.level at *
    omega
  exact Nat.not_succ_le_self _ l

lemma van_factor (b : a.G = F * H) (z : eval x F = 0) (h : eval x H ≠ 0)
    (n : ℕ) : Van a x 0 n F := by
  have v := van_curve (a:=a) (x:=x) (by rw [b,map_mul,z,zero_mul]) 0 n
  rw [b,mul_comm] at v
  exact v.cancel (fun y hy => zero_dvd_iff.mpr ((mul_eq_zero.mp (zero_dvd_iff.mp hy)).resolve_left h))

lemma stable_van (e : ∀ n, Van a x 0 n F) (g : eval x G = 0) (h : eval x H ≠ 0)
    (d : F ∣ H * D a G - G * D a H) (n : ℕ) : Van a x 0 n G := by
  induction n with
  | zero => exact fun _ j => (Nat.not_lt_zero _ j).elim
  | succ n ih =>
    have t := (van_multiple d (e n)).add (ih.mul (D a H))
    rw [sub_add_cancel] at t
    exact vstep.mpr ⟨zero_dvd_iff.mpr g,t.cancel (fun y hy => zero_dvd_iff.mpr
      ((mul_eq_zero.mp (zero_dvd_iff.mp hy)).resolve_left h))⟩

theorem constant_ratio (p : a.i ≠ a.j) (u : eval x (pderiv a.j a.G) ≠ 0)
    (f : Irreducible F) (e : ∀ n, Van a x 0 n F) (h : eval x H ≠ 0)
    (d : F ∣ H * D a G - G * D a H) :
    ∃ c : ℚ, F ∣ G - C c * H := by
  let c := eval x G / eval x H
  refine ⟨c,high_contact p u f e (stable_van (H:=H) e ?_ h ?_)⟩
  · rw [map_sub,map_mul,eval_C]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ h).symm
  · rw [show D a (G - C c * H) = D a G - C c * D a H from by simp [D],
      show H * (D a G - C c * D a H) - (G - C c * H) * D a H = H * D a G - G * D a H by ring]
    exact d

end
end Fifths.Jet

/-! ## Bracket -/

namespace Fifths.Jet
open MvPolynomial Finset
noncomputable section

variable {R : Type} [CommRing R] {A B : Form R}
    {a : Axis R} {x : Fin 2 → R} {p : R} {n : ℕ}

def bracket (a : Axis R) (H G : Form R) := H * D a G - G * D a H

def mix (f : Fin n → Form R) (v : Fin n → R) : Form R := ∑ i, C (v i) * f i

def tail {α : Type} (f : Fin (n+1) → α) (i : Fin n) := f i.succ
def shrink (a : Axis R) (f : Fin (n+1) → Form R) : Fin n → Form R :=
  fun i => bracket a (f 0) (f i.succ)

def test (a : Axis R) : (m : ℕ) → (Fin m → Form R) → Form R
  | 0, _ => 1
  | m+1, f => f 0 * test a m (shrink a f)

lemma mix_head (f : Fin (n+1) → Form R) (v : Fin (n+1) → R) :
    mix f v = C (v 0) * f 0 + mix (tail f) (tail v) := Fin.sum_univ_succ _

lemma d_sum (s : Finset (Fin n)) (f : Fin n → Form R) :
    D a (∑ i ∈ s, f i) = ∑ i ∈ s, D a (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [D]
  | @insert i s h ih => rw [sum_insert h,sum_insert h,show D a _ = D a (f i) + D a (∑ k ∈ s, f k)
      from tang_add ..,ih]

lemma bracket_mix (f : Fin (n+1) → Form R) (v : Fin n → R) :
    bracket a (f 0) (mix (tail f) v) = mix (shrink a f) v := by
  simp only [bracket,mix,shrink,tail,d_sum,mul_sum,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [D,tang_C_mul]
  ring

lemma bracket_head (f : Fin (n+1) → Form R) (v : Fin (n+1) → R) :
    bracket a (f 0) (mix f v) = mix (shrink a f) (tail v) := by
  rw [← bracket_mix,mix_head]
  simp only [bracket,D,tang_add,tang_C_mul]
  ring

lemma Van.bracket (u : Van a x p (n+1) A) (B : Form R) :
    Van a x p n (bracket a B A) :=
  ((vstep.mp u).2.left _).sub (u.low.mul _)

lemma test_unit (hp : Prime p) (f : Fin n → Form R) (v : Fin n → R)
    (h : ¬p ∣ eval x (test a n f)) (e : Van a x p n (mix f v)) : ∀ i, p ∣ v i := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [test,map_mul] at h
    have t := e.bracket (f 0)
    rw [bracket_head] at t
    have w := ih _ _ (fun g => h (dvd_mul_of_dvd_right g _)) t
    have b : p ∣ eval x (mix (tail f) (tail v)) := by
      rw [mix,map_sum]
      apply dvd_sum
      intro i _
      rw [map_mul,eval_C]
      exact dvd_mul_of_dvd_left (w _) _
    have k := (vstep.mp e).1
    rw [mix_head,map_add,map_mul,eval_C] at k
    have l : p ∣ v 0 * eval x (f 0) := (dvd_add_left b).mp k
    exact Fin.cases ((hp.dvd_or_dvd l).resolve_right (fun g => h (dvd_mul_of_dvd_left g _))) w

end
end Fifths.Jet

/-! ## Indep -/

namespace Fifths.Jet
open MvPolynomial Finset
noncomputable section

def Free (F : Curve.RF) {n : ℕ} (f : Fin n → Curve.RF) :=
  ∀ v : Fin n → ℚ, F ∣ mix f v → ∀ i, v i = 0

variable {F : Curve.RF} {n : ℕ} {a : Axis ℚ} {f : Fin (n+1) → Curve.RF}

lemma Free.head (h : Free F f) : ¬ F ∣ f 0 := by
  intro e
  let v : Fin (n+1) → ℚ := fun i => if i=0 then 1 else 0
  have b : mix f v = f 0 := by
    rw [mix,sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [v]
    · intro i _ d; simp [v,d]
  have t := h v (b.symm ▸ e) 0
  simp [v] at t

def Anchor (F : Curve.RF) (a : Axis ℚ) (H : Curve.RF) :=
  ∃ x : Curve.RatSite, eval x (pderiv a.j a.G) ≠ 0 ∧
    (∀ t, Van a x 0 t F) ∧ eval x H ≠ 0

lemma Free.shrink_free (h : Free F f) (ir : Irreducible F) (ij : a.i ≠ a.j)
    (anc : Anchor F a (f 0)) : Free F (shrink a f) := by
  intro v hv
  rw [← bracket_mix] at hv
  obtain ⟨x,p,e,u⟩ := anc
  obtain ⟨c,r⟩ := constant_ratio ij p ir e u hv
  let w : Fin (n+1) → ℚ := Fin.cons (-c) v
  have e : mix f w = mix (tail f) v - C c * f 0 := by
    rw [mix_head,show w 0 = -c from rfl,show tail w = v from rfl,map_neg]
    ring
  have g := h w (e.symm ▸ r)
  exact fun i => g i.succ

lemma degree_deriv (G : Curve.RF) (i : Fin 2) :
    (pderiv i G).totalDegree ≤ G.totalDegree := by
  by_cases t : pderiv i G = 0
  · simp [t]
  exact (Curve.partial_degree t).le

lemma degree_D (a : Axis ℚ) (G : Curve.RF) :
    (D a G).totalDegree ≤ a.G.totalDegree + G.totalDegree := by
  apply (totalDegree_sub ..).trans
  exact max_le ((totalDegree_mul ..).trans (Nat.add_le_add (degree_deriv ..) (degree_deriv ..)))
    ((totalDegree_mul ..).trans (Nat.add_le_add (degree_deriv ..) (degree_deriv ..)))

lemma degree_shrink {s : ℕ} (u : a.G.totalDegree ≤ s)
    (h : ∀ i, (f i).totalDegree ≤ s) (i : Fin n) :
    (shrink a f i).totalDegree ≤ 3*s := by
  apply (totalDegree_sub ..).trans
  have e (j : Fin (n+1)) : (D a (f j)).totalDegree ≤ s+s :=
    (degree_D ..).trans (Nat.add_le_add u (h j))
  refine max_le ((totalDegree_mul ..).trans ?_) ((totalDegree_mul ..).trans ?_)
  · exact (Nat.add_le_add (h 0) (e i.succ)).trans (by omega)
  · exact (Nat.add_le_add (h i.succ) (e 0)).trans (by omega)

lemma test_ok {f : Fin n → Curve.RF} {s : ℕ} (ir : Irreducible F) (ij : a.i ≠ a.j)
    (u : a.G.totalDegree ≤ s) (h : ∀ i, (f i).totalDegree ≤ s)
    (anc : ∀ H : Curve.RF, H.totalDegree ≤ 4^n*s → ¬F ∣ H → Anchor F a H)
    (fr : Free F f) :
    ¬F ∣ test a n f ∧ (test a n f).totalDegree ≤ 4^n*s := by
  induction n generalizing s with
  | zero => exact ⟨(Curve.irreducible_prime ir).not_dvd_one,by simp [test]⟩
  | succ n ih =>
    have b : s + 4^n*(3*s) ≤ 4^(n+1)*s := by
      rw [pow_succ]
      linarith only [Nat.le_mul_of_pos_left s (Nat.one_le_pow n 4 (by decide))]
    have t := anc (f 0) ((h 0).trans (by omega)) fr.head
    obtain ⟨l,r⟩ := ih (f:=shrink a f) (s:=3*s) (by omega) (degree_shrink u h)
      (fun H m => anc H (by omega)) (fr.shrink_free ir ij t)
    rw [test]
    exact ⟨fun d => ((Curve.irreducible_prime ir).dvd_or_dvd d).elim fr.head l,
      (totalDegree_mul ..).trans ((Nat.add_le_add (h 0) r).trans b)⟩

end
end Fifths.Jet
