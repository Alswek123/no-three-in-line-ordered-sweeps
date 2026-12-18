import GridInterpolation
import CurveModels
import CurveEstimates

/-! ## Model -/

namespace Fifths
open MvPolynomial Finset
noncomputable section

variable {F : Poly} {N d : ℕ} {S : Finset Site}

def modelExp (d : ℕ) := Curve.cost (Curve.width d) (1*d)
def valueExp (d : ℕ) := 1 + (d + modelExp d)

lemma in_box (a : S ⊆ board N) {x : Site} (hx : x ∈ S) : Curve.InBox N 1 x := by
  intro i
  obtain ⟨j,k⟩ := mem_board.mp (a hx) i
  rw [pow_one]
  omega

lemma kernel_model (n : 2 ≤ N) (hw : Curve.width d ≤ N) (a : S ⊆ board N)
    (f : Irreducible F) (deg : F.totalDegree = d)
    (z : ∀ x ∈ S, eval (Curve.rat x) F = 0) :
    ∃ v : Fin (Curve.width d) → ℤ, v ≠ 0 ∧ (∀ x ∈ S, eval x (Curve.build v) = 0) ∧
      ∀ i, (v i).natAbs ≤ N^(modelExp d) := by
  have b (x : S) (i : Fin (Curve.width d)) :
      (Curve.cloud d x.val i).natAbs ≤ N^(1*d) :=
    Curve.power_bound (by omega) (in_box a x.property) (Curve.monId_le i)
  obtain ⟨v,h,r,w⟩ := Curve.kernel n hw _ (Curve.cloud_drop f.ne_zero deg.le S z) _ b
  exact ⟨v,h,fun x hx => by rw [Curve.build_eval]; exact r ⟨x,hx⟩,w⟩

lemma kernel_value (n : 2 ≤ N) (hw : Curve.width d ≤ N)
    {v : Fin (Curve.width d) → ℤ} (h : ∀ i, (v i).natAbs ≤ N^(modelExp d))
    {x : Site} (hx : x ∈ board N) : (eval x (Curve.build v)).natAbs ≤ N^(valueExp d) := by
  rw [Curve.build_eval]
  apply (natAbs_sum ..).trans
  calc
    _ ≤ ∑ _ : Fin (Curve.width d), N^d * N^(modelExp d) := by
      apply sum_le_sum
      intro i _
      rw [Int.natAbs_mul]
      apply Nat.mul_le_mul _ (h i)
      simpa using Curve.power_bound (by omega : 1 ≤ N)
        (in_box (show board N ⊆ board N from by rfl) hx) (Curve.monId_le i)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
        valueExp,pow_add,pow_one,pow_add]
      exact Nat.mul_le_mul_right _ hw

lemma build_rat_ne {v : Fin (Curve.width d) → ℤ} (v0 : v ≠ 0) :
    Curve.overQ (Curve.build v) ≠ 0 := by
  rw [Curve.overQ_build]
  apply Curve.build_ne
  intro h
  apply v0
  ext i
  exact_mod_cast (show (v i:ℚ) = 0 from congrFun h i)

lemma unique_model (f : Irreducible F) (deg : F.totalDegree = d)
    (h : d^2 < S.card) (z : ∀ x ∈ S, eval (Curve.rat x) F = 0)
    {G : Poly} (g : G ≠ 0) (e : G.totalDegree ≤ d)
    (y : ∀ x ∈ S, eval (Curve.rat x) G = 0) :
    ∀ x : QSite, eval x F ≠ 0 → eval x G ≠ 0 := by
  have div : F ∣ G := by
    by_contra nd
    have c := Curve.bezout (z:=fun x : S => Curve.rat x.val) f nd
      (Curve.rat_inj.comp Subtype.val_injective) (fun i => z _ i.property) (fun i => y _ i.property)
    rw [Fintype.card_coe,deg] at c
    exact (not_le.mpr h) (c.trans (by rw [sq]; gcongr))
  obtain ⟨R,rfl⟩ := div
  have a := (mul_ne_zero_iff.mp g).2
  rw [Curve.degree_prod f.ne_zero a,deg] at e
  have t := totalDegree_eq_zero_iff_eq_C.mp (show R.totalDegree = 0 by omega)
  have b : coeff 0 R ≠ 0 := fun k => a (t.trans (by rw [k,map_zero]))
  intro x nx
  rw [map_mul]
  exact mul_ne_zero nx (by rwa [t,eval_C])

end
end Fifths

/-! ## Bridge -/

namespace Fifths
open MvPolynomial Finset
noncomputable section

variable {F : Poly} {N d L : ℕ} {S : Finset Site}

def Tau (N B L : ℕ) := ∀ m : ℕ, 0 < m → m ≤ N^B → m.divisors.card ≤ L

lemma common_eval {x y : Site} {G : Curve.Form ℤ} (z : eval y G = 0) :
    (common x y:ℤ) ∣ eval x G := by
  obtain ⟨A,B,_,e⟩ := Curve.split_diff (show (0:Fin 2) ≠ 1 by decide) x G
  have u (i) : (common x y:ℤ) ∣ y i - x i := Int.natCast_dvd.mpr (common_dvd x y i)
  have r := e y
  rw [z,zero_sub] at r
  rw [← dvd_neg,r]
  exact dvd_add (dvd_mul_of_dvd_left (u 0) _) (dvd_mul_of_dvd_left (u 1) _)

lemma curve_bridges (n : 2 ≤ N) (hw : Curve.width d ≤ N) (a : S ⊆ board N)
    (f : Irreducible F) (deg : F.totalDegree = d)
    (h : d^2 < (traceOn S F).card) (t : Tau N (valueExp d) L) :
    Bridges (S \ traceOn S F) (traceOn S F) L := by
  let V := traceOn S F
  have u : V ⊆ S := filter_subset ..
  have z : ∀ x ∈ V, eval (Curve.rat x) F = 0 := fun _ hx => (mem_filter.mp hx).2
  obtain ⟨v,v0,y,b⟩ := kernel_model n hw (u.trans a) f deg z
  have g := unique_model f deg h z (build_rat_ne v0)
    (by rw [Curve.overQ_build]; exact Curve.build_degree _)
    (fun x hx => by rw [Curve.rat_eval,y x hx,Int.cast_zero])
  have ne (x : Site) (hx : x ∈ S \ V) : eval x (Curve.build v) ≠ 0 := by
    obtain ⟨m,o⟩ := mem_sdiff.mp hx
    have p := g (Curve.rat x) (fun e => o (mem_filter.mpr ⟨m,e⟩))
    rw [Curve.rat_eval] at p
    exact_mod_cast p
  exact bridges_of_value _ ne (fun x hx => t _ (Int.natAbs_pos.mpr (ne x hx))
    (kernel_value n hw b (a (mem_sdiff.mp hx).1))) (fun _ _ y' hy => common_eval (y y' hy))

end
end Fifths

/-! ## Quad -/

namespace Fifths
open MvPolynomial Finset
noncomputable section

def six : Finset Curve.Exp := {Curve.exps 2 0,Curve.exps 1 1,Curve.exps 0 2,
  Curve.exps 1 0,Curve.exps 0 1,Curve.exps 0 0}

lemma six_cover {e : Curve.Exp} (b : Curve.wt e ≤ 2) : e ∈ six := by
  have l (a c : ℕ) : e = Curve.exps a c ↔ e 0 = a ∧ e 1 = c :=
    ⟨fun t => by rw [t]; simp,fun t => Curve.exp_ext t.1 t.2⟩
  unfold Curve.wt at b
  simp only [six,mem_insert,mem_singleton,l]
  omega

lemma exps_eq (a b c d : ℕ) :
    Curve.exps a b = Curve.exps c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrArg (fun e : Curve.Exp => e 0) h,congrArg (fun e : Curve.Exp => e 1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

abbrev ZPoly := Curve.Form ℤ
def cf (G : ZPoly) (a b : ℕ) := coeff (Curve.exps a b) G

lemma cf_deg {G : ZPoly} {e : Curve.Exp} (h : e ∈ G.support) :
    Curve.wt e ≤ G.totalDegree := by rw [← Curve.sum_wt]; exact le_totalDegree h

lemma six_sum {G : ZPoly} (h : G.totalDegree ≤ 2) :
    G = ∑ e ∈ six, monomial e (coeff e G) := by
  apply (as_sum G).trans
  apply sum_subset (fun e he => six_cover ((cf_deg he).trans h))
  intro e _ he
  simp [not_ne_iff.mp (mt mem_support_iff.mpr he)]

def binary (A B C x y : ℤ) := A*x^2 + B*x*y + C*y^2

lemma quad_eval {G : ZPoly} (h : G.totalDegree ≤ 2) (x : Site) :
    eval x G = binary (cf G 2 0) (cf G 1 1) (cf G 0 2) (x 0) (x 1) +
      (cf G 1 0) * x 0 + (cf G 0 1) * x 1 + cf G 0 0 := by
  conv_lhs => rw [six_sum h,map_sum]
  simp [six,exps_eq,Curve.mono_formula,cf,binary]
  ring

lemma cf_nonzero {G : ZPoly} (g : G ≠ 0) (h : G.totalDegree ≤ 2) :
    cf G 2 0 ≠ 0 ∨ cf G 1 1 ≠ 0 ∨ cf G 0 2 ≠ 0 ∨
      cf G 1 0 ≠ 0 ∨ cf G 0 1 ≠ 0 ∨ cf G 0 0 ≠ 0 := by
  by_contra! e
  apply g
  rw [six_sum h]
  unfold cf at e
  simp [six,exps_eq,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2]

lemma cf_bound {N d : ℕ} {v : Fin (Curve.width d) → ℤ}
    (b : ∀ i, (v i).natAbs ≤ N) (i j : ℕ) :
    (cf (Curve.build v) i j).natAbs ≤ N := by
  unfold cf
  by_cases h : Curve.wt (Curve.exps i j) ≤ d
  · obtain ⟨k,e⟩ := Curve.monId_surj h
    rw [← e,Curve.build_coeff]
    exact b _
  have a : coeff (Curve.exps i j) (Curve.build v) = 0 := by
    by_contra y
    exact h ((cf_deg (mem_support_iff.mpr y)).trans (Curve.build_degree _))
  simp [a]

end
end Fifths

/-! ## Factor -/

namespace Fifths
open Finset

variable {S : Finset Site} {a b c u v w : ℤ}

def lin (x : Site) (a b c : ℤ) (y : Site) :=
  a*(y 0-x 0) + b*(y 1-x 1) + c

lemma lin_card (h : Cap S) (x : Site) (n : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (e : ∀ y ∈ S, lin x a b c y = 0) : S.card ≤ 2 := by
  by_contra! k
  obtain ⟨p,hp,q,hq,r,hr,i,j,l⟩ := two_lt_card.mp k
  have f := e p hp
  have g := e q hq
  have t := e r hr
  unfold lin at f g t
  have z := h _ hp _ hq _ hr i.symm j.symm l.symm
  rcases n with n|n|n
  · apply mul_ne_zero n z
    unfold det
    linear_combination (r 1-p 1)*(g-f) - (q 1-p 1)*(t-f)
  · apply mul_ne_zero n z
    unfold det
    linear_combination (q 0-p 0)*(t-f) - (r 0-p 0)*(g-f)
  · by_cases m : a = 0
    · by_cases o : b = 0
      · exact n (by simpa [m,o] using f)
      apply mul_ne_zero o z
      unfold det
      linear_combination (q 0-p 0)*(t-f) - (r 0-p 0)*(g-f)
    apply mul_ne_zero m z
    unfold det
    linear_combination (r 1-p 1)*(g-f) - (q 1-p 1)*(t-f)

lemma factor_card (h : Cap S) (x : Site)
    (m : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (n : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (e : ∀ y ∈ S, lin x a b c y * lin x u v w y = 0) : S.card ≤ 4 := by
  let T := S.filter fun y => lin x a b c y = 0
  have j : T ⊆ S := filter_subset ..
  have f := lin_card (h.sub j) x m fun _ hy => (mem_filter.mp hy).2
  have g : (S \ T).card ≤ 2 := by
    apply lin_card (h.sub sdiff_subset) x n
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    exact (mul_eq_zero.mp (e y a)).resolve_left (fun t => b (mem_filter.mpr ⟨a,t⟩))
  have := card_sdiff_add_card_eq_card j
  omega

variable {A B C : ℤ}

lemma degenerate_card (h : Cap S) (x : Site) (m : a ≠ 0 ∨ b ≠ 0)
    (n : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (d : binary A B C (-b) a = 0)
    (e : ∀ y ∈ S, binary A B C (y 0-x 0) (y 1-x 1) + c * (lin x a b 0 y) = 0) :
    S.card ≤ 4 := by
  unfold binary at d
  rcases m with p|p
  · apply factor_card (a:=a) (b:=b) (c:=0) (u:=A*a) (v:=B*a-A*b) (w:=c*a^2)
      h x (Or.inl p)
    · by_contra! r
      have z := (mul_eq_zero.mp r.1).resolve_right p
      have j := (mul_eq_zero.mp (by simpa [z] using r.2.1 : B*a=0)).resolve_right p
      have t : C * a^2 = 0 := by simpa [z,j] using d
      exact n.elim (fun i => i z) (fun l => l.elim (fun i => i j)
        (fun i => i ((mul_eq_zero.mp t).resolve_right (pow_ne_zero _ p))))
    intro y hy
    have g := e y hy
    unfold binary lin at g
    unfold lin
    linear_combination a^2*g - (y 1-x 1)^2*d
  · apply factor_card (a:=a) (b:=b) (c:=0) (u:=B*b-C*a) (v:=C*b) (w:=c*b^2)
      h x (Or.inr (Or.inl p))
    · by_contra! r
      have z := (mul_eq_zero.mp r.2.1).resolve_right p
      have j := (mul_eq_zero.mp (by simpa [z] using r.1 : B*b=0)).resolve_right p
      have t : A * b^2 = 0 := by simpa [z,j] using d
      exact n.elim (fun i => i ((mul_eq_zero.mp t).resolve_right (pow_ne_zero _ p)))
        (fun l => l.elim (fun i => i j) (fun i => i z))
    intro y hy
    have g := e y hy
    unfold binary lin at g
    unfold lin
    linear_combination b^2*g - (y 0-x 0)^2*d

end Fifths

/-! ## Tangent -/

namespace Fifths
open Finset

variable {x y : Site} {A B C a b u v : ℤ}

lemma prim (ne : y ≠ x) : ∃ m n : ℤ, m*step x y 0 + n*step x y 1 = 1 := by
  let m := Int.gcdA (y 0-x 0) (y 1-x 1)
  let n := Int.gcdB (y 0-x 0) (y 1-x 1)
  refine ⟨m,n,?_⟩
  apply mul_left_cancel₀ (show (common x y:ℤ) ≠ 0 by exact_mod_cast (common_pos ne).ne')
  rw [mul_add,mul_left_comm _ m,mul_left_comm (common x y:ℤ) n,step_mul,step_mul,
    mul_one,mul_comm m,mul_comm n]
  exact (Int.gcd_eq_gcd_ab _ _).symm

lemma tangent_div (pr : ∃ m n : ℤ, m*u+n*v=1) (l : binary A B C u v ∣ a*u+b*v) :
    binary A B C u v ∣ binary A B C (-b) a := by
  obtain ⟨m,n,e⟩ := pr
  let f := binary A B C u v
  let k := n*a-m*b
  have t : -b ≡ k*u [ZMOD f] := by
    rw [Int.modEq_iff_dvd,show k*u- -b = n*(a*u+b*v) from by unfold k; linear_combination -b*e]
    exact dvd_mul_of_dvd_right l _
  have s : a ≡ k*v [ZMOD f] := by
    rw [Int.modEq_iff_dvd,show k*v-a = -m*(a*u+b*v) from by unfold k; linear_combination a*e]
    exact dvd_mul_of_dvd_right l _
  have c : binary A B C (-b) a ≡ binary A B C (k*u) (k*v) [ZMOD f] :=
    ((Int.ModEq.mul_left A (t.pow 2)).add ((Int.ModEq.mul_left B t).mul s)).add
      (Int.ModEq.mul_left C (s.pow 2))
  rw [show binary A B C (k*u) (k*v) = k^2*f from by unfold f binary; ring] at c
  have d := Int.modEq_iff_dvd.mp c.symm
  exact (dvd_sub_left (dvd_mul_left f (k^2))).mp d

lemma direction_div (ne : y ≠ x)
    (e : binary A B C (y 0-x 0) (y 1-x 1) + lin x a b 0 y = 0) :
    binary A B C (step x y 0) (step x y 1) ∣ binary A B C (-b) a := by
  apply tangent_div (prim ne)
  refine ⟨-(common x y:ℤ),?_⟩
  apply mul_left_cancel₀ (show (common x y:ℤ) ≠ 0 by exact_mod_cast (common_pos ne).ne')
  unfold lin binary at e
  rw [← step_mul x y 0,← step_mul x y 1] at e
  unfold binary
  linear_combination e

end Fifths

/-! ## Row -/

namespace Fifths
open Finset

variable {S : Finset Site} {x y z : Site} {A B C r t : ℤ} {H L : ℕ}

lemma roots_two {I : Type} (V : Finset I) (u v : I → ℤ)
    (inj : ∀ i ∈ V, ∀ j ∈ V, u i = u j → v i = v j → i = j)
    (m : B ≠ 0 ∨ C ≠ 0) (p : r ≠ 0)
    (f : ∀ i ∈ V, u i = t) (q : ∀ i ∈ V, binary A B C (u i) (v i) = r) :
    V.card ≤ 2 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,a,b,c⟩ := two_lt_card.mp h
  have e (l : I) (hl : l ∈ V) : A*t^2 + B*t*v l + C*(v l)^2 = r := by
    simpa [binary,f l hl] using q l hl
  have d (l : I) (hl : l ∈ V) (n : i ≠ l) : B*t + C*(v i + v l) = 0 := by
    have z : v i - v l ≠ 0 := sub_ne_zero.mpr fun g =>
      n (inj i hi l hl ((f i hi).trans (f l hl).symm) g)
    apply mul_left_cancel₀ z
    rw [mul_zero]
    linear_combination e i hi - e l hl
  have m0 : v j - v k ≠ 0 := sub_ne_zero.mpr fun g =>
    c (inj j hj k hk ((f j hj).trans (f k hk).symm) g)
  have w : C * (v j - v k) = 0 := by linear_combination d j hj a - d k hk b
  have z := (mul_eq_zero.mp w).resolve_right m0
  have y : B*t = 0 := by simpa [z] using d j hj a
  have u0 := (mul_eq_zero.mp y).resolve_left (m.resolve_right (not_not.mpr z))
  exact p (by simpa [z,u0] using (e i hi).symm)

def signed (n : ℤ) := n.natAbs.divisors.image (fun d : ℕ => (d:ℤ)) ∪
  n.natAbs.divisors.image (fun d : ℕ => -(d:ℤ))

lemma signed_mem {n d : ℤ} (p : n ≠ 0) (h : d ∣ n) : d ∈ signed n := by
  have a : d.natAbs ∈ n.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h,(Int.natAbs_pos.mpr p).ne'⟩
  rcases Int.natAbs_eq d with e|e
  · exact mem_union_left _ (mem_image.mpr ⟨_,a,e.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,a,e.symm⟩)

lemma row_two {V : Finset Site} {n : ℤ} (u v : Site → ℤ)
    (inj : ∀ i ∈ V, ∀ j ∈ V, u i = u j → v i = v j → i = j)
    (m : B ≠ 0 ∨ C ≠ 0) (p : n ≠ 0) (l : n.natAbs.divisors.card ≤ L)
    (b : ∀ i ∈ V, (u i).natAbs ≤ H) (hp : 0 < H)
    (d : ∀ i ∈ V, binary A B C (u i) (v i) ∣ n) :
    V.card ≤ 12*L*H := by
  let I := Icc (-(H:ℤ)) (H:ℤ)
  let f (i : Site) := (u i,binary A B C (u i) (v i))
  have a : (signed n).card ≤ 2*L := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans l) (card_image_le.trans l))
  have c : I.card ≤ 3*H := by unfold I; rw [Int.card_Icc]; omega
  have r : V.card ≤ 2*(I ×ˢ signed n).card := by
    apply card_le_mul_card_image_of_maps_to (f:=f)
    · intro i hi
      have := b i hi
      exact mem_product.mpr ⟨mem_Icc.mpr (by change -(H:ℤ) ≤ u i ∧ u i ≤ (H:ℤ); omega),signed_mem p (d i hi)⟩
    · rintro ⟨t,r⟩ hr
      let s := V.filter fun i => f i = (t,r)
      have e (i : Site) (hi : i ∈ s) : u i = t ∧ binary A B C (u i) (v i) = r :=
        Prod.mk.inj (mem_filter.mp hi).2
      by_cases z : r = 0
      · have g : s = ∅ := by
          ext i
          simp
          intro hi
          have y := d i (mem_filter.mp hi).1
          rw [(e i hi).2,z,zero_dvd_iff] at y
          exact p y
        change s.card ≤ _
        simp [g]
      exact roots_two s u v (fun i hi j hj =>
        inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) m z
          (fun i hi => (e i hi).1) (fun i hi => (e i hi).2)
  rw [card_product] at r
  exact r.trans ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul c a)).trans_eq (by ring))

end Fifths

/-! ## Int -/

namespace Fifths
open Finset

variable {S : Finset Site} {x : Site} {H L : ℕ} {A B C a b : ℤ}

def near (S : Finset Site) (H : ℕ) (x : Site) :=
  S.filter fun y => y ≠ x ∧ height x y ≤ H

lemma arcs_sum (S : Finset Site) (H : ℕ) :
    (arcs S H).card = ∑ x ∈ S, (near S H x).card := by
  have e : ∑ x ∈ S, ((arcs S H).filter fun e => e.1 = x).card = (arcs S H).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_true_of_mem fun e he => (mem_arcs.mp he).1
  rw [← e]
  apply sum_congr rfl
  intro x hx
  refine card_bij (fun e _ => e.2) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    obtain ⟨h,rfl⟩ := mem_filter.mp hij
    exact mem_filter.mpr (mem_arcs.mp h).2
  · intro i hi j hj h
    exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h
  · intro y hy
    exact ⟨(x,y),mem_filter.mpr ⟨mem_arcs.mpr ⟨hx,mem_filter.mp hy⟩,rfl⟩,rfl⟩

lemma tangent_ne (h : Cap S) (k : 4 < S.card)
    (n : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (e : ∀ y ∈ S, binary A B C (y 0-x 0) (y 1-x 1) + lin x a b 0 y = 0) :
    binary A B C (-b) a ≠ 0 := by
  intro d
  apply not_le.mpr k
  by_cases p : a ≠ 0 ∨ b ≠ 0
  · exact degenerate_card (c:=1) h x p n d (fun y hy => by rw [one_mul]; exact e _ hy)
  push_neg at p
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < S.card by omega) x
  have t : y 1 - x 1 ≠ 0 ∨ -(y 0-x 0) ≠ 0 := by
    by_contra! w
    apply ne
    funext i
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> omega
  have z (u) (hu : u ∈ S) : binary A B C (u 0-x 0) (u 1-x 1) = 0 := by
    simpa [lin,p.1,p.2] using e u hu
  exact degenerate_card (c:=0) h x t n (by rw [neg_neg]; exact z _ hy)
    fun y hy => by rw [z y hy,zero_mul,add_zero]

lemma tangent_row (h : Cap S) (hx : x ∈ S)
    (n : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (e : ∀ y ∈ S, binary A B C (y 0-x 0) (y 1-x 1) + lin x a b 0 y = 0)
    (p : binary A B C (-b) a ≠ 0)
    (l : (binary A B C (-b) a).natAbs.divisors.card ≤ L) (hp : 0 < H) :
    (near S H x).card ≤ 12*L*H := by
  let u (y : Site) := step x y 0
  let v (y : Site) := step x y 1
  let V := near S H x
  have d (y) (hy : y ∈ V) : binary A B C (u y) (v y) ∣ binary A B C (-b) a := by
    obtain ⟨m,t,_⟩ := mem_filter.mp hy
    exact direction_div t (e _ m)
  have j (y) (hy : y ∈ V) (z) (hz : z ∈ V) (g : u y = u z) (f : v y = v z) : y = z := by
    obtain ⟨o,r,_⟩ := mem_filter.mp hy
    obtain ⟨s,w,_⟩ := mem_filter.mp hz
    by_contra ne
    exact h x hx y o z s r w (Ne.symm ne) (step_det g f)
  have k (y) (hy : y ∈ V) (i) : (step x y i).natAbs ≤ H :=
    (step_le (mem_filter.mp hy).2.1 _).trans (mem_filter.mp hy).2.2
  by_cases t : B ≠ 0 ∨ C ≠ 0
  · exact row_two u v j t p l (fun y hy => k y hy 0) hp d
  have m := n.resolve_right t
  apply row_two (A:=C) (B:=B) (C:=A) v u (fun y a z b f g => j y a z b g f)
    (Or.inr m) p l (fun y hy => k y hy 1) hp
  intro y hy
  rw [show binary C B A (v y) (u y) = binary A B C (u y) (v y) by unfold binary; ring]
  exact d y hy

end Fifths

/-! ## Val -/

namespace Fifths
open Finset MvPolynomial
noncomputable section

def conicExp := (1+modelExp 2)*11

variable {A B C D u v : ℤ} {N M L H : ℕ} {S : Finset Site}

lemma grad_size (m : 2 ≤ M) (a : A.natAbs ≤ M) (b : B.natAbs ≤ M)
    (d : D.natAbs ≤ M) (i : u.natAbs ≤ M) (j : v.natAbs ≤ M) :
    (2*A*u+B*v+D).natAbs ≤ 4*M^2 := by
  apply (Int.natAbs_add_le ..).trans
  apply (Nat.add_le_add (Int.natAbs_add_le ..) d).trans
  simp only [Int.natAbs_mul]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) i)
    (Nat.mul_le_mul b j)) le_rfl).trans (by norm_num; nlinarith)

lemma disc_size (m : 2 ≤ M) (a : A.natAbs ≤ M) (b : B.natAbs ≤ M)
    (c : C.natAbs ≤ M) (i : u.natAbs ≤ 4*M^2) (j : v.natAbs ≤ 4*M^2) :
    (binary A B C u v).natAbs ≤ M^11 := by
  apply (Int.natAbs_add_le ..).trans
  apply (Nat.add_le_add (Int.natAbs_add_le ..) le_rfl).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul a (Nat.pow_le_pow_left i 2))
    (Nat.mul_le_mul (Nat.mul_le_mul b i) j)) (Nat.mul_le_mul c (Nat.pow_le_pow_left j 2))).trans
  have h : 48 ≤ M^6 := le_trans (by decide : 48 ≤ 2^6) (Nat.pow_le_pow_left m _)
  nlinarith only [Nat.mul_le_mul_right (M^5) h]

lemma conic_bound (n : 2 ≤ N) (h : Cap S) (k : 4 < S.card) (a : S ⊆ board N)
    {v : Fin (Curve.width 2) → ℤ} (b : ∀ i, (v i).natAbs ≤ N^(modelExp 2))
    (g : v ≠ 0) (z : ∀ y ∈ S, eval y (Curve.build v) = 0)
    (t : Tau N conicExp L) : Internal S (12*L) := by
  let G := Curve.build v
  have e (y : Site) (hy : y ∈ S) := (quad_eval (Curve.build_degree v) y).symm.trans (z y hy)
  have f : cf G 2 0 ≠ 0 ∨ cf G 1 1 ≠ 0 ∨ cf G 0 2 ≠ 0 := by
    by_contra! r
    have j := cf_nonzero (Curve.build_ne g) (Curve.build_degree _)
    rw [show Curve.build v = G from rfl,r.1,r.2.1,r.2.2] at j
    simp only [ne_eq,not_true_eq_false,false_or] at j
    apply not_le.mpr k
    apply le_trans (lin_card h 0 j ?_) (by decide)
    intro y hy
    have u := e y hy
    change binary (cf G 2 0) (cf G 1 1) (cf G 0 2) _ _ + _ + _ + _ = 0 at u
    simpa [lin,r.1,r.2.1,r.2.2,binary] using u
  intro H hp
  rw [arcs_sum]
  have w (x) (hx : x ∈ S) : (near S H x).card ≤ 12*L*H := by
    let A := cf G 2 0
    let B := cf G 1 1
    let C := cf G 0 2
    let u := 2*A*x 0+B*x 1+cf G 1 0
    let w := 2*C*x 1+B*x 0+cf G 0 1
    have eq (y) (hy : y ∈ S) :
        binary A B C (y 0-x 0) (y 1-x 1) + lin x u w 0 y = 0 := by
      have p := e x hx
      have q := e y hy
      unfold lin u w A B C G
      unfold binary at *
      linear_combination q-p
    have d := tangent_ne h k f eq
    apply tangent_row h hx f eq d _ hp
    apply t _ (Int.natAbs_pos.mpr d)
    rw [conicExp,pow_mul]
    let M := N^(1+modelExp 2)
    have i : N ≤ M := Nat.le_self_pow (by omega) _
    have j := n.trans i
    have l (r s) : (cf G r s).natAbs ≤ M := (cf_bound b r s).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have o (r) : (x r).natAbs ≤ M :=
      (show (x r).natAbs ≤ N by simpa using in_box a hx r).trans i
    apply disc_size j (l _ _) (l _ _) (l _ _)
    · rw [Int.natAbs_neg]
      exact grad_size j (l _ _) (l _ _) (l _ _) (o _) (o _)
    exact grad_size j (l _ _) (l _ _) (l _ _) (o _) (o _)
  exact (sum_le_sum w).trans_eq (by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; ring)

end
end Fifths

/-! ## Internal -/

namespace Fifths
open MvPolynomial Finset
noncomputable section

variable {S : Finset Site} {N d h t H : ℕ} {F : Poly}

lemma linear_cap (n : 2 ≤ N) (hw : Curve.width 1 ≤ N) (a : S ⊆ board N)
    (c : Cap S) (f : Irreducible F) (deg : F.totalDegree = 1)
    (z : ∀ x ∈ S, eval (Curve.rat x) F = 0) : S.card ≤ 2 := by
  obtain ⟨v,v0,y,_⟩ := kernel_model n hw a f deg z
  let G := Curve.build v
  have g : G.totalDegree ≤ 2 := (Curve.build_degree _).trans (by decide)
  have w (i j : ℕ) (b : i+j = 2) : cf G i j = 0 := by
    by_contra e
    have t := (cf_deg (mem_support_iff.mpr (show coeff (Curve.exps i j) G ≠ 0 from e))).trans
      (Curve.build_degree v)
    simp [Curve.wt,b] at t
  have p := cf_nonzero (Curve.build_ne v0) g
  have w1 := w 2 0 rfl
  have w2 := w 1 1 rfl
  have w3 := w 0 2 rfl
  rw [show Curve.build v = G from rfl,w1,w2,w3] at p
  simp only [ne_eq,not_true_eq_false,false_or] at p
  apply lin_card c 0 p
  intro x hx
  have e : eval x G = 0 := y x hx
  rw [quad_eval g] at e
  simpa [w1,w2,w3,binary,lin] using e

theorem arc_energy (S : Finset Site) (H : ℕ) :
    ((arcs S H).card:ℝ) ≤ 2 * Curve.energy S * H := by
  have b (x : Site) : ((near S H x).card:ℝ) ≤ Curve.row S x * H := by
    calc
      _ = ∑ _ ∈ near S H x, (1:ℝ) := by simp
      _ ≤ ∑ y ∈ near S H x, Curve.weight x y * H := by
        apply sum_le_sum
        intro y hy
        obtain ⟨_,n,d⟩ := mem_filter.mp hy
        have q : 0 < (Curve.height x y:ℝ) := by exact_mod_cast height_pos n
        rw [Curve.weight,le_inv_mul_iff₀ q,mul_one]
        exact Nat.cast_le.mpr d
      _ ≤ ∑ y ∈ S, Curve.weight x y * H :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; unfold Curve.weight; positivity)
      _ = _ := by rw [← sum_mul]; rfl
  rw [arcs_sum,Nat.cast_sum]
  exact (sum_le_sum (fun x _ => b x)).trans_eq (by rw [← sum_mul,Curve.energy]; ring)

theorem internal_high (a : S ⊆ board N) (b : N ≤ h^t) (big : Curve.sufficient d t ≤ h)
    (f : Irreducible F) (d3 : 3 ≤ d) (deg : F.totalDegree = d)
    (z : ∀ x ∈ S, eval (Curve.rat x) F = 0) :
    Internal S (2*h^3) := by
  have e := Curve.finite_energy big f d3 deg (S:=S) (fun x hx i =>
    (show (x i).natAbs ≤ N by simpa using in_box a hx i).trans b) z
  intro H _
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (arc_energy S H).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg H)).trans
  push_cast
  exact le_of_eq (by ring)

end
end Fifths

/-! ## Finite -/

namespace Fifths
open MvPolynomial Finset
noncomputable section

structure Conditions (N R L U J : ℕ) : Prop extends Scale N R L U where
  two : 2 ≤ N
  threshold : 2 ≤ U
  degree : J ≤ U
  width : ∀ d ≤ J, Curve.width d ≤ N
  bridges : ∀ d ≤ J, Tau N (valueExp d) L
  conic : ∃ b : ℕ, Tau N conicExp b ∧ 12*b ≤ L
  higher : ∀ d ≤ J, ∃ h t : ℕ, N ≤ h^t ∧ Curve.sufficient d t ≤ h ∧ 2*h^3 ≤ L

def PointCount (N R U J : ℕ) : Prop :=
  ∀ Q : Poly, Irreducible Q → J < Q.totalDegree → Q.totalDegree < R^2 →
    (traceOn (board N) Q).card ≤ Q.totalDegree * U

variable {S : Finset Site} {N R L U J : ℕ}

lemma Internal.mono {B : ℕ} (i : Internal S B) (l : B ≤ L) : Internal S L :=
  fun h p => (i h p).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l))

lemma remove (sc : Conditions N R L U J) (pc : PointCount N R U J) (b : S.card ≤ R^4)
    (a : S ⊆ board N) (c : Cap S) : Removable S U L := by
  intro Q q w
  let V := traceOn S Q
  have u : V ⊆ S := filter_subset ..
  have z : ∀ x ∈ V, eval (Curve.rat x) Q = 0 := fun _ hx => (mem_filter.mp hx).2
  let d := Q.totalDegree
  have small : d < R^2 := by
    by_contra! t
    have v : R^4 ≤ d * U := by
      rw [show 4 = 2+2 from rfl,pow_add]
      exact Nat.mul_le_mul t sc.rad_le
    exact (not_le.mpr w) (((card_le_card u).trans b).trans v)
  have j : d ≤ J := by
    by_contra! t
    have v : V ⊆ traceOn (board N) Q := fun x hx => mem_filter.mpr ⟨a (u hx),z x hx⟩
    exact (not_le.mpr w) ((card_le_card v).trans (pc Q q t small))
  have g : d^2 < V.card := by
    rw [sq]
    exact (Nat.mul_le_mul_left _ (j.trans sc.degree)).trans_lt w
  have l := sc.width d j
  refine ⟨curve_bridges sc.two l a q rfl g (sc.bridges _ j),?_⟩
  have p : 0 < d := trace_pos q ((Nat.zero_le _).trans_lt w)
  rcases (show d=1 ∨ d=2 ∨ 3 ≤ d by omega) with e|e|e
  · have v := linear_cap sc.two (sc.width 1 (by omega)) (u.trans a) (c.sub u) q e z
    exact False.elim ((not_le.mpr w) (v.trans (sc.threshold.trans (Nat.le_mul_of_pos_left U p))))
  · obtain ⟨v,ne,y,s⟩ := kernel_model sc.two (sc.width 2 (by omega)) (u.trans a) q e z
    obtain ⟨t,m,r⟩ := sc.conic
    rw [e] at g
    exact (conic_bound sc.two (c.sub u) g (u.trans a) s ne y m).mono r
  · obtain ⟨h,t,k,m,r⟩ := sc.higher _ j
    exact (internal_high (u.trans a) k m q e rfl z).mono r

theorem finite_secants (sc : Conditions N R L U J) (pc : PointCount N R U J)
    (b : S.card ≤ R^4) (a : S ⊆ board N) (c : Cap S) {H : ℕ} (p : 1 ≤ H) :
    (arcs S H).card ≤ 4644 * L^2 * R^5 * H :=
  short_of_remove sc.toScale b a c
    (fun _ s => remove sc pc ((card_le_card s).trans b) (s.trans a) (c.sub s)) p

theorem finite_grid (sc : Conditions N R L U J) (pc : PointCount N R U J)
    (b : S.card ≤ R^4) (a : MaxCap N S) {l : ℕ} (v : N ≤ 2^l) :
    N ≤ S.card + 9288 * L^2 * R^5 * (l+1) := by
  exact (grid_bound a sc.board_pos v (fun _ p => finite_secants sc pc b a.1 a.2.1 p)).trans_eq
    (by ring)

end
end Fifths
