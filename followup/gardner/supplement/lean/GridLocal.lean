import GridJets
import CurveEstimates

/-! ## Split -/

namespace Fifths.Jet
open MvPolynomial Finset
noncomputable section

variable {a : Axis ℤ} {x y : Curve.Site} {p : ℤ} {n : ℕ}

/-- Divided differences as polynomial identities, allowing differentiation. -/
lemma split_form {i j : Fin 2} (ij : i ≠ j) (x : Curve.Site) (G : Form ℤ) :
    ∃ A B : Form ℤ, eval x B = eval x (pderiv j G) ∧
      G - C (eval x G) = (X i-C (x i))*A + (X j-C (x j))*B := by
  induction G using MvPolynomial.induction_on with
  | C v => exact ⟨0,0,by simp,by simp⟩
  | add F G h k =>
    obtain ⟨A,B,b,e⟩ := h
    obtain ⟨U,V,d,f⟩ := k
    refine ⟨A+U,B+V,by simp [b,d],?_⟩
    simp only [map_add]
    linear_combination e + f
  | mul_X G l h =>
    obtain ⟨A,B,b,e⟩ := h
    have : l=i ∨ l=j := by omega
    rcases this with rfl|rfl
    · refine ⟨A*X l+C (eval x G),B*X l,?_,?_⟩
      · simp [pderiv_mul,pderiv_X_of_ne ij,b]; ring
      · simp only [map_mul,eval_X]
        linear_combination X l * e
    · refine ⟨A*X l,B*X l+C (eval x G),?_,?_⟩
      · simp [pderiv_mul,b]; ring
      · simp only [map_mul,eval_X]
        linear_combination X l * e

lemma eliminate_form (ij : a.i ≠ a.j) (fx : eval x a.G = 0)
    (smooth : ¬p ∣ eval x (pderiv a.j a.G))
    {G : Form ℤ} (gx : eval x G = 0) :
    ∃ B W V : Form ℤ, (¬p ∣ eval x B) ∧
      B * G = (X a.i - C (x a.i)) * W + V * a.G ∧
      ∀ y : Curve.Site, y ≠ x → Curve.Same p y x →
        eval y a.G = 0 → eval y G = 0 → eval y W = 0 := by
  obtain ⟨A,B,b,e⟩ := split_form ij x a.G
  obtain ⟨U,V,_,g⟩ := split_form ij x G
  rw [fx,map_zero,sub_zero] at e
  rw [gx,map_zero,sub_zero] at g
  have t : ¬p ∣ eval x B := by rwa [b]
  let W := B*U-A*V
  have r : B * G = (X a.i - C (x a.i)) * W + V * a.G := by
    unfold W
    linear_combination B*g-V*e
  refine ⟨B,W,V,t,r,?_⟩
  intro y ne s f z
  have c := s.unit_at (dvd_refl p) t
  have q : y a.i - x a.i ≠ 0 := by
    intro l
    have v := congrArg (eval y) e
    simp only [f,map_add,map_sub,map_mul,eval_X,eval_C,l,zero_mul,zero_add] at v
    have d := (mul_eq_zero.mp v.symm).resolve_right (fun w => c (w.symm ▸ dvd_zero _))
    apply ne
    funext k
    have h : k=a.i ∨ k=a.j := by omega
    rcases h with rfl|rfl <;> omega
  have v := congrArg (eval y) r
  simp only [f,z,map_add,map_sub,map_mul,eval_X,eval_C,mul_zero,add_zero] at v
  exact (mul_eq_zero.mp v.symm).resolve_left q

end
end Fifths.Jet

/-! ## Cluster -/

namespace Fifths.Jet
open MvPolynomial Finset
noncomputable section

variable {a : Axis ℤ} {x y : Curve.Site} {p : ℤ} {n : ℕ} {G : Form ℤ}

lemma Van.same (h : Van a x p n G) (s : Curve.Same p y x) : Van a y p n G := by
  intro k r
  have b := dvd_add (s.eval_diff ((D a)^[k] G)) (h k r)
  simpa only [atD,sub_add_cancel] using b

lemma cluster_van (ij : a.i ≠ a.j) (pp : Prime p)
    {S : Finset Curve.Site} (hx : x ∈ S) (l : n ≤ S.card)
    (same : ∀ y ∈ S, ∀ z ∈ S, Curve.Same p y z)
    (zero : ∀ y ∈ S, eval y a.G = 0) (sm : ¬p ∣ eval x (pderiv a.j a.G))
    (g : ∀ y ∈ S, eval y G = 0) : Van a x p n G := by
  induction n generalizing S x G with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    obtain ⟨B,W,V,u,e,q⟩ := eliminate_form ij (zero x hx) sm (g x hx)
    have w : Van a x p n W := by
      by_cases nn : n=0
      · subst n; exact fun _ h => (Nat.not_lt_zero _ h).elim
      have k : n ≤ (S.erase x).card := by rw [card_erase_of_mem hx]; omega
      obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (S.erase x).card)
      have s := same y (mem_of_mem_erase hy) x hx
      apply Van.same _ s.flip
      exact ih hy k (fun _ hi _ hj => same _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj))
        (fun z hz => zero z (mem_of_mem_erase hz)) (s.unit_at (dvd_refl p) sm)
        (fun z hz => q z (mem_erase.mp hz).1 (same _ (mem_of_mem_erase hz) x hx)
          (zero z (mem_of_mem_erase hz)) (g z (mem_of_mem_erase hz)))
    apply Van.cancel (B:=B) (fun _ h => (pp.dvd_or_dvd h).resolve_left u)
    rw [e]
    exact (w.bump (by simp)).add ((van_curve (zero x hx) _ _).left V)

end
end Fifths.Jet

/-! ## Drop -/

namespace Fifths.Jet
open MvPolynomial Finset
noncomputable section

def cols (d : ℕ) (i : Fin (Curve.width d)) : Form ℤ := monomial (Curve.monId i) 1

lemma cols_eval (d : ℕ) (i : Fin (Curve.width d)) (y : Curve.Site) :
    eval y (cols d i) = Curve.cloud d y i := by
  simp [cols,Curve.cloud,Curve.mono_formula]

lemma mix_cols {d : ℕ} (v : Fin (Curve.width d) → ℤ) :
    mix (cols d) v = Curve.build v := by
  simp [mix,cols,Curve.build,Curve.mono_formula]

variable {n : ℕ} {S : Finset Curve.Site} {p : ℕ} {a : Axis ℤ}

lemma primitive {I : Type} (A : I → Fin n → ℤ) (hp : p.Prime)
    (v : Fin n → ℤ) (ne : v ≠ 0) (h : ∀ i, ∑ j, A i j * v j = 0) :
    ∃ w : Fin n → ℤ, (∃ j, ¬(p:ℤ) ∣ w j) ∧ ∀ i, ∑ j, A i j * w j = 0 := by
  classical
  obtain ⟨j,e⟩ := Function.ne_iff.mp ne
  change v j ≠ 0 at e
  let P (m : ℕ) := ∃ w : Fin n → ℤ, (w j).natAbs = m ∧ w j ≠ 0 ∧
    ∀ i, ∑ k, A i k * w k = 0
  have b : ∃ m, P m := ⟨_,v,rfl,e,h⟩
  obtain ⟨w,f,g,r⟩ := Nat.find_spec b
  refine ⟨w,?_,r⟩
  by_contra! l
  choose u z using l
  have y : u j ≠ 0 := fun t => g (by rw [z,t,mul_zero])
  have k (i) : ∑ k, A i k * u k = 0 := by
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    rw [mul_sum,mul_zero]
    exact (sum_congr rfl fun m _ => by rw [mul_left_comm,← z]).trans (r i)
  have c := Nat.find_min' b (show P (u j).natAbs from ⟨u,rfl,y,k⟩)
  rw [z,Int.natAbs_mul,Int.natAbs_natCast] at f
  have := Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr y)
  omega

lemma sample_drop {d N : ℕ} (hp : p.Prime) (ij : a.i ≠ a.j)
    (gap : (Curve.width d).factorial * (N^d)^(Curve.width d) < p^((Curve.width d).choose 2))
    (b : ∀ y ∈ S, Curve.InBox N 1 y) (n : 2 ≤ N)
    (same : ∀ y ∈ S, ∀ z ∈ S, Curve.Same (p:ℤ) y z)
    (zero : ∀ y ∈ S, eval y a.G = 0)
    (sm : ∀ y ∈ S, ¬(p:ℤ) ∣ eval y (pderiv a.j a.G)) :
    Curve.DropRank (fun y : S => Curve.cloud d y.val) := by
  intro r
  · let z := fun i => (r i).val
    have dv := Curve.det_dvd (Nat.prime_iff_prime_int.mp hp) ij (dvd_refl _)
      (pow_one (p:ℤ)) a.G z (cols d)
      (fun i j => same _ (r i).property _ (r j).property) (fun i => zero _ (r i).property)
      (fun i => sm _ (r i).property)
    let M := Curve.sample (fun y : S => Curve.cloud d y.val) r
    have eq : Curve.values z (cols d) = M := by ext i j; exact cols_eval ..
    rw [eq] at dv
    have ub : M.det.natAbs < p^((Curve.width d).choose 2) := by
      apply lt_of_le_of_lt _ gap
      apply Curve.det_bound
      intro i j
      simpa only [one_mul] using Curve.power_bound (by omega : 1 ≤ N)
        (b _ (r i).property) (Curve.monId_le j)
    change M.det = 0
    by_contra! h
    have x : p^((Curve.width d).choose 2) ∣ M.det.natAbs :=
      Int.natCast_dvd.mp (by rw [Nat.cast_pow]; exact dv)
    exact (not_le.mpr ub) (Nat.le_of_dvd (Int.natAbs_pos.mpr h) x)

end
end Fifths.Jet

/-! ## Local -/

namespace Fifths.Jet
open MvPolynomial Finset
noncomputable section

variable {S : Finset Curve.Site} {p d N : ℕ} {a : Axis ℤ}

def checkPoly (a : Axis ℤ) (d : ℕ) :=
  pderiv a.j a.G * test a (Curve.width d) (cols d)

lemma checked {x : Curve.Site} (h : ¬(p:ℤ) ∣ eval x (checkPoly a d)) :
    (¬(p:ℤ) ∣ eval x (pderiv a.j a.G)) ∧
    (¬(p:ℤ) ∣ eval x (test a (Curve.width d) (cols d))) := by
  rw [checkPoly,map_mul] at h
  exact ⟨fun e => h (dvd_mul_of_dvd_left e _),fun e => h (dvd_mul_of_dvd_right e _)⟩

lemma local_count (hp : p.Prime) (ij : a.i ≠ a.j) (n : 2 ≤ N) (l : Curve.width d ≤ N)
    (gap : (Curve.width d).factorial * (N^d)^(Curve.width d) < p^((Curve.width d).choose 2))
    (b : ∀ y ∈ S, Curve.InBox N 1 y)
    (same : ∀ y ∈ S, ∀ z ∈ S, Curve.Same (p:ℤ) y z)
    (zero : ∀ y ∈ S, eval y a.G = 0)
    (good : ∀ y ∈ S, ¬(p:ℤ) ∣ eval y (checkPoly a d)) :
    S.card ≤ Curve.width d := by
  by_contra! k
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt k)
  have u := sample_drop hp ij gap b n same zero (fun y hy => (checked (good y hy)).1)
  have e (y : S) (j : Fin (Curve.width d)) : (Curve.cloud d y.val j).natAbs ≤ N^d := by
    simpa only [one_mul] using Curve.power_bound (by omega : 1 ≤ N)
      (b _ y.property) (Curve.monId_le j)
  obtain ⟨v,t,w,_⟩ := Curve.kernel n l _ u d e
  obtain ⟨v,⟨i,ne⟩,r⟩ := primitive _ hp v t w
  have h (y : Curve.Site) (hy : y ∈ S) : eval y (mix (cols d) v) = 0 := by
    rw [mix_cols,Curve.build_eval]
    exact r ⟨y,hy⟩
  have q := Nat.prime_iff_prime_int.mp hp
  exact ne (test_unit q (cols d) v (checked (good x hx)).2
    (cluster_van ij q hx k.le same zero (checked (good x hx)).1 h) i)

lemma per_prime {D : ℕ} (hp : p.Prime) (ij : a.i ≠ a.j) (n : 2 ≤ N) (l : Curve.width d ≤ N)
    (gap : (Curve.width d).factorial * (N^d)^(Curve.width d) < p^((Curve.width d).choose 2))
    (b : ∀ y ∈ S, Curve.InBox N 1 y) (deg : a.G.totalDegree ≤ D)
    (zero : ∀ y ∈ S, eval y a.G = 0)
    (good : ∀ y ∈ S, ¬(p:ℤ) ∣ eval y (checkPoly a d)) :
    S.card ≤ p*D*Curve.width d := by
  letI : Fact p.Prime := ⟨hp⟩
  let r := Curve.residue p a.i a.j
  have e : (S.image r).card ≤ p*D :=
    (Curve.residue_count ij a.G S zero (fun y hy => (checked (good y hy)).1)).trans
      (Nat.mul_le_mul_left _ deg)
  rw [card_eq_sum_card_fiberwise (t:=S.image r) (f:=r) (fun y hy => mem_image_of_mem r hy)]
  have t (i : ZMod p × ZMod p) :
      (S.filter fun y => r y = i).card ≤ Curve.width d := by
    apply local_count hp ij n l gap
    · exact fun y hy => b _ (mem_filter.mp hy).1
    · exact fun y hy z hz => Curve.residue_same ij
        ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
    · exact fun y hy => zero _ (mem_filter.mp hy).1
    exact fun y hy => good _ (mem_filter.mp hy).1
  apply (sum_le_sum fun i _ => t i).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ e

end
end Fifths.Jet

/-! ## Rational -/

namespace Fifths.Jet
open MvPolynomial Finset
noncomputable section

def rational (a : Axis ℤ) : Axis ℚ := ⟨Curve.overQ a.G,a.i,a.j⟩

lemma test_map (a : Axis ℤ) {r : ℕ} (f : Fin r → Form ℤ) :
    Curve.overQ (test a r f) = test (rational a) r (fun i => Curve.overQ (f i)) := by
  induction r with
  | zero => simp [test,Curve.overQ]
  | succ r ih =>
    rw [test,test,show Curve.overQ (f 0 * test a r (shrink a f)) =
      Curve.overQ (f 0) * Curve.overQ (test a r (shrink a f)) from map_mul _ _ _,ih]
    congr 2
    ext1 i
    simp [rational,shrink,bracket,D,tang,Curve.overQ,pderiv_map]

lemma cols_free {F : Curve.RF} (q : F ≠ 0) {k : ℕ} (p : k < F.totalDegree) :
    Free F (fun i => Curve.overQ (cols k i)) := by
  intro v h
  have e : mix (fun i => Curve.overQ (cols k i)) v = Curve.build v := by
    simp [mix,Curve.build,cols,Curve.overQ,Curve.mono_formula]
  rw [e] at h
  have t : v = 0 := by
    by_contra w
    exact Curve.small_not_dvd q (Curve.build_ne w) ((Curve.build_degree _).trans_lt p) h
  exact fun i => congrFun t i

lemma cols_degree {k : ℕ} (i : Fin (Curve.width k)) :
    (Curve.overQ (cols k i)).totalDegree ≤ k := by
  unfold Curve.overQ cols
  rw [map_monomial]
  exact (totalDegree_monomial_le _ _).trans ((Curve.sum_wt _).le.trans (Curve.monId_le i))

lemma check_map (a : Axis ℤ) (k : ℕ) :
    Curve.overQ (checkPoly a k) = pderiv a.j (Curve.overQ a.G) *
      test (rational a) (Curve.width k) (fun i => Curve.overQ (cols k i)) := by
  rw [Curve.overQ_deriv,← test_map]
  exact map_mul _ _ _

end
end Fifths.Jet

/-! ## Anchor -/

namespace Fifths.Jet
open MvPolynomial Finset
noncomputable section

variable {S : Finset Curve.Site} {a : Axis ℚ} {F H : Curve.RF} {d k : ℕ}

lemma partial_good (q : Irreducible F) (e : a.G = F * H) (h : ¬F ∣ H)
    (m : pderiv a.j F ≠ 0) : ¬ F ∣ pderiv a.j a.G := by
  rw [e,pderiv_mul]
  intro v
  have t := (dvd_add_left (dvd_mul_right F _)).mp v
  exact ((Curve.irreducible_prime q).dvd_or_dvd t).elim
    (Curve.small_not_dvd q.ne_zero m (Curve.partial_degree m)) h

lemma anchor_at (e : a.G = F*H) {x : Curve.RatSite} (z : eval x F = 0)
    {P : Curve.RF} (h : eval x (pderiv a.j a.G * P) ≠ 0) : Anchor F a P := by
  rw [map_mul] at h
  obtain ⟨p,l⟩ := mul_ne_zero_iff.mp h
  have g : eval x H ≠ 0 := by
    intro b
    simp [e,pderiv_mul,z,b] at p
  exact ⟨x,p,van_factor e z g,l⟩

def except (k : ℕ) := 4 + 4^(Curve.width k)*4

lemma rich_test (q : Irreducible F) (deg : F.totalDegree = d)
    (e : a.G = F * H) (h : ¬ F ∣ H) (m : pderiv a.j F ≠ 0)
    (g : a.G.totalDegree ≤ 4*d)
    (z : ∀ x ∈ S, eval (Curve.rat x) F = 0)
    (big : except k * d^2 < S.card) :
    ∀ P : Curve.RF, P.totalDegree ≤ 4^(Curve.width k)*(4*d) → ¬F ∣ P → Anchor F a P := by
  intro P b t
  have w : ¬ F ∣ pderiv a.j a.G * P := fun v =>
    ((Curve.irreducible_prime q).dvd_or_dvd v).elim (partial_good q e h m) t
  by_contra l
  have y (x : S) : eval (Curve.rat x.val) (pderiv a.j a.G * P) = 0 :=
    not_ne_iff.mp fun n => l (anchor_at e (z _ x.property) n)
  have r := Curve.bezout (z:=fun x : S => Curve.rat x.val) q w
    (Curve.rat_inj.comp Subtype.val_injective) (fun x => z _ x.property) y
  rw [Fintype.card_coe,deg] at r
  apply (not_le.mpr big)
  exact r.trans ((Nat.mul_le_mul_left d ((totalDegree_mul ..).trans
    (Nat.add_le_add ((degree_deriv _ _).trans g) b))).trans_eq (by unfold except; ring))

lemma check_ok {a : Axis ℤ} (q : Irreducible F) (ij : a.i ≠ a.j) (deg : F.totalDegree = d)
    (e : Curve.overQ a.G = F * H) (h : ¬ F ∣ H) (m : pderiv a.j F ≠ 0)
    (g : (Curve.overQ a.G).totalDegree ≤ 4*d)
    (z : ∀ x ∈ S, eval (Curve.rat x) F = 0)
    (big : except k * d^2 < S.card) (lt : k < d) :
    ¬ F ∣ Curve.overQ (checkPoly a k) ∧
      (Curve.overQ (checkPoly a k)).totalDegree ≤ except k*d := by
  have t := rich_test (a:=rational a) q deg e h m g z big
  have b (i : Fin (Curve.width k)) : (Curve.overQ (cols k i)).totalDegree ≤ 4*d :=
    (cols_degree i).trans (by omega)
  obtain ⟨l,v⟩ := test_ok (a:=rational a) q ij g b t
    (cols_free q.ne_zero (by omega))
  rw [check_map]
  exact ⟨fun u => ((Curve.irreducible_prime q).dvd_or_dvd u).elim
    (partial_good (a:=rational a) q e h m) l,
    (totalDegree_mul ..).trans ((Nat.add_le_add ((degree_deriv _ _).trans g) v).trans_eq
      (by unfold except; ring))⟩

end
end Fifths.Jet
