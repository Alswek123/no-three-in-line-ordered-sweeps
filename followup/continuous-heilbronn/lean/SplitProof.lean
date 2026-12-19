import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Index
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Real.Sqrt

/-! ## Base -/

namespace Heal
abbrev Row (R : Type*) := Fin 3 → R
variable {R : Type*} [CommRing R]

/-- The alternating product of three rows, in label order 0,1,2. -/
def alt (A B C : Row R) : R :=
  A 0 * (B 1 * C 2 - B 2 * C 1) + A 1 * (B 2 * C 0 - B 0 * C 2) +
  A 2 * (B 0 * C 1 - B 1 * C 0)

def vand (x : Row R) := (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)

lemma vand_alt (x : Row R) : vand x = alt (x^0) (x^1) (x^2) := by
  simp only [vand,alt,Pi.pow_apply]
  ring

lemma swap12 (a b c : Row R) : alt b a c = -alt a b c := by unfold alt; ring
lemma swap23 (a b c : Row R) : alt a c b = -alt a b c := by unfold alt; ring
lemma swap13 (a b c : Row R) : alt c b a = -alt a b c := by unfold alt; ring
lemma cyc1 (a b c : Row R) : alt b c a = alt a b c := by unfold alt; ring
lemma cyc2 (a b c : Row R) : alt c a b = alt a b c := by unfold alt; ring
lemma eq12 (a c : Row R) : alt a a c = 0 := by unfold alt; ring
lemma eq13 (a b : Row R) : alt a b a = 0 := by unfold alt; ring
lemma eq23 (a b : Row R) : alt a b b = 0 := by unfold alt; ring
lemma smul1 (s : R) (a b c : Row R) :
    alt (s • a) b c = s * alt a b c := by
  simp only [alt,Pi.smul_apply,smul_eq_mul]
  ring
lemma neg1 (a b c : Row R) :
    alt (-a) b c = -alt a b c := by
  simp only [alt,Pi.neg_apply]
  ring
lemma add1 (a b c d : Row R) :
    alt (a+d) b c = alt a b c + alt d b c := by
  simp only [alt,Pi.add_apply]
  ring
lemma sub1 (a b c d : Row R) :
    alt (a-d) b c = alt a b c - alt d b c := by
  simp only [alt,Pi.sub_apply]
  ring
lemma zero1 (b c : Row R) :
    alt 0 b c = 0 := by
  simp only [alt,Pi.zero_apply]
  ring
lemma smul2 (s : R) (a b c : Row R) :
    alt a (s • b) c = s * alt a b c := by
  simp only [alt,Pi.smul_apply,smul_eq_mul]
  ring
lemma neg2 (a b c : Row R) :
    alt a (-b) c = -alt a b c := by
  simp only [alt,Pi.neg_apply]
  ring
lemma add2 (a b c d : Row R) :
    alt a (b+d) c = alt a b c + alt a d c := by
  simp only [alt,Pi.add_apply]
  ring
lemma sub2 (a b c d : Row R) :
    alt a (b-d) c = alt a b c - alt a d c := by
  simp only [alt,Pi.sub_apply]
  ring
lemma zero2 (a c : Row R) :
    alt a 0 c = 0 := by
  simp only [alt,Pi.zero_apply]
  ring
lemma smul3 (s : R) (a b c : Row R) :
    alt a b (s • c) = s * alt a b c := by
  simp only [alt,Pi.smul_apply,smul_eq_mul]
  ring
lemma neg3 (a b c : Row R) :
    alt a b (-c) = -alt a b c := by
  simp only [alt,Pi.neg_apply]
  ring
lemma add3 (a b c d : Row R) :
    alt a b (c+d) = alt a b c + alt a b d := by
  simp only [alt,Pi.add_apply]
  ring
lemma sub3 (a b c d : Row R) :
    alt a b (c-d) = alt a b c - alt a b d := by
  simp only [alt,Pi.sub_apply]
  ring
lemma zero3 (a b : Row R) :
    alt a b 0 = 0 := by
  simp only [alt,Pi.zero_apply]
  ring

def perm (A B C : Row R) : R :=
  A 0 * (B 1 * C 2 + B 2 * C 1) + A 1 * (B 2 * C 0 + B 0 * C 2) +
  A 2 * (B 0 * C 1 + B 1 * C 0)

/-- Product with a second alternant. Each surviving permutation is relative to the first. -/
lemma alt_mul (a b c u v w : Row R) :
    alt a b c * alt u v w =
      perm (a*u) (b*v) (c*w) + perm (a*v) (b*w) (c*u) + perm (a*w) (b*u) (c*v) -
      perm (a*u) (b*w) (c*v) - perm (a*w) (b*v) (c*u) - perm (a*v) (b*u) (c*w) := by
  simp only [perm,alt,Pi.mul_apply]
  ring

lemma perm_mul (a b c u v w : Row R) :
    perm a b c * alt u v w =
      alt (a*u) (b*v) (c*w) + alt (a*v) (b*w) (c*u) + alt (a*w) (b*u) (c*v) -
      alt (a*u) (b*w) (c*v) - alt (a*w) (b*v) (c*u) - alt (a*v) (b*u) (c*w) := by
  simp only [perm,alt,Pi.mul_apply]
  ring

/-- The three decimal digits of the code are the exponents, most significant first. -/
def mon (x y z : Row R) (n : ℕ) : Row R := x^(n/100) * y^(n/10%10) * z^(n%10)

def blade (x y z : Row R) (u v w : ℕ) := alt (mon x y z u) (mon x y z v) (mon x y z w)

def orbit (x y z : Row R) (u v w : ℕ) :=
  blade x y z u v w + blade y z x u v w + blade z x y u v w

end Heal

/-! ## Setup -/

namespace Heal.Split
variable {R : Type} [CommRing R]

def wedge (x : Row R) (i j k : ℕ) := alt (x^i) (x^j) (x^k)

/-- The five-term expansion with unscaled Vandermonde. -/
theorem five (x : Row R) :
    vand x ^ 3 = wedge x 0 3 6 - 3*wedge x 0 4 5 - 3*wedge x 1 2 6 +
      6*wedge x 1 3 5 - 15*wedge x 2 3 4 := by
  simp only [wedge,vand,alt,Pi.pow_apply]
  ring


variable {K : Type} [Field K] {x y : Row K} {μ : K}

def Repeated (x y : Row K) := ∃ i j, i ≠ j ∧ x i = x j ∧ y i = y j
def Corner (x y : Row K) := ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  x i = x j ∧ y i = y k ∧ x i ≠ x k ∧ y i ≠ y j

def W (μ : K) (x y : Row K) := vand x ^ 3 + μ * vand y ^ 3

lemma cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

lemma vand_zero (x : Row K) :
    vand x = 0 ↔ ∃ i j, i ≠ j ∧ x i = x j := by
  simp only [vand,mul_eq_zero,sub_eq_zero]
  constructor
  · rintro ((u|u)|u)
    · exact ⟨1,0,by decide,u⟩
    · exact ⟨2,0,by decide,u⟩
    exact ⟨2,1,by decide,u⟩
  rintro ⟨i,j,ne,h⟩
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    first | contradiction | exact Or.inl (Or.inl h) | exact Or.inl (Or.inl h.symm) |
      exact Or.inl (Or.inr h) | exact Or.inl (Or.inr h.symm) | exact Or.inr h | exact Or.inr h.symm

lemma coincidences (a : vand x = 0) (b : vand y = 0) : Repeated x y ∨ Corner x y := by
  by_cases h : Repeated x y
  · exact Or.inl h
  right
  obtain ⟨i,j,e,p⟩ := (vand_zero _).mp a
  obtain ⟨k,l,f,q⟩ := (vand_zero _).mp b
  have u : ∀ i j k, i ≠ j → i ≠ k → x i = x j → y i = y k → Corner x y := by
    intro s t w m n c d
    have g : x s ≠ x w := fun v => h ⟨s,w,n,v,d⟩
    have z : y s ≠ y t := fun v => h ⟨s,t,m,c,v⟩
    exact ⟨s,t,w,m,n,fun v => g (v ▸ c),c,d,g,z⟩
  rcases (show i=k ∨ i=l ∨ j=k ∨ j=l by omega) with g|g|g|g
  · subst k;exact u _ _ _ e f p q
  · subst l;exact u _ _ _ e f.symm p q.symm
  · subst k;exact u _ _ _ e.symm f p.symm q
  subst l;exact u _ _ _ e.symm f.symm p.symm q.symm

lemma two_cubes {a b : K} (n : ∀ c, c^3 ≠ μ) :
    a^3 + μ*b^3 = 0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro e
    by_cases v : b=0
    · rw [v,zero_pow (by decide : 3 ≠ 0),mul_zero,add_zero] at e
      exact ⟨by by_contra d; exact pow_ne_zero 3 d e,v⟩
    apply False.elim
    apply n (-a/b)
    rw [div_pow,div_eq_iff (pow_ne_zero 3 v)]
    linear_combination -e
  rintro ⟨rfl,rfl⟩
  simp

theorem zero_iff (n : ∀ c, c^3 ≠ μ) :
    W μ x y = 0 ↔ Repeated x y ∨ Corner x y := by
  rw [W,two_cubes n]
  refine ⟨fun h => coincidences h.1 h.2,?_⟩
  rw [vand_zero,vand_zero]
  rintro (⟨i,j,u,a,b⟩|⟨i,j,k,u,v,_,a,b,_⟩)
  · exact ⟨⟨i,j,u,a⟩,⟨i,j,u,b⟩⟩
  exact ⟨⟨i,j,u,a⟩,⟨i,k,v,b⟩⟩

end Heal.Split

/-! ## Wedges -/

namespace Heal.Split
noncomputable section
variable {K : Type} [Field K]

def e (x : Row K) := x^3
def a1 (_x : Row K) : Row K := -1
def a2 (x : Row K) : Row K := (6:K) • (x^5)
def a3 (x : Row K) : Row K := (15:K) • (x^4)
def b1 (x : Row K) := x^6
def b2 (x : Row K) := x
def b3 (x : Row K) := x^2

def raw (x : Row K) :=
  alt (e x) (a1 x) (b1 x) + alt (e x) (a2 x) (b2 x) - alt (e x) (a3 x) (b3 x) -
    alt (a1 x) (a2 x) (a3 x) / 30 - 3 * alt (b1 x) (b2 x) (b3 x)

def four (x : Row K) :=
  alt (e x) (a1 x - b2 x) (b1 x + a2 x) - alt (e x) (a3 x) (b3 x) -
    alt (a1 x) (a2 x) (a3 x + (30:K) • e x) / 30 -
    3 * alt (b1 x) (b2 x) (b3 x + (3:K)⁻¹ • e x)

lemma sign (x : Row K) : alt (e x) (a3 x) (b3 x) = 15 * wedge x 2 3 4 := by
  rw [e,a3,b3,smul2,cyc1 (x^2),wedge]

lemma first_expansion (d : (30:K) ≠ 0) (x : Row K) : vand x ^ 3 = raw x := by
  rw [five,raw,sign]
  simp only [a1,a2,a3,b1,b2,b3,e,smul2,smul3,neg1,neg2,wedge,pow_zero,pow_one]
  rw [swap12 (1 : Row K) (x^3) (x^6),swap23 (1 : Row K) (x^4) (x^5),
    cyc1 x (x^3) (x^5),cyc2 x (x^2) (x^6)]
  have t (u : K) : 15*(6*(- -u)) / 30 = 3*u := by
    rw [div_eq_iff d];ring
  rw [t]
  ring

lemma second_expansion (d : (30:K) ≠ 0) (g : (3:K) ≠ 0) (x : Row K) : raw x = four x := by
  rw [raw,four]
  simp only [sub2,add3,smul3]
  rw [swap23 (e x) (b1 x) (b2 x),swap23 (e x) (a2 x) (b2 x),
    cyc1 (e x) (a1 x) (a2 x),cyc1 (e x) (b1 x) (b2 x)]
  rw [add_div,mul_div_cancel_left₀ _ d,mul_add 3,← mul_assoc 3 (3:K)⁻¹,
    mul_inv_cancel₀ g]
  ring

theorem four_wedges (d : (30:K) ≠ 0) (g : (3:K) ≠ 0) (x : Row K) :
    vand x ^ 3 = four x := (first_expansion d x).trans (second_expansion d g x)

end
end Heal.Split

/-! ## Rational -/

namespace Heal.Split
noncomputable section
open Finset
variable {K : Type} [Field K]

def A (i : Fin 4) (z : K) := ![1,1,-(z^3)⁻¹,z^3] i
def B (i : Fin 4) (z : K) := ![-(z^3)⁻¹-(z^2)⁻¹,-(15*z),6*z^2,(z^2)⁻¹] i
def C (i : Fin 4) (z : K) := ![z^3+6*z^2,z⁻¹,15*z+30,z⁻¹+(3:K)⁻¹] i
def weight (K : Type) [Field K] (i : Fin 4) : K := ![1,1,-(30:K)⁻¹,-3] i

def volume (x : Row K) := x 0 * x 1 * x 2
def nz (x : Row K) := ∀ l, x l ≠ 0
def term (x : Row K) (i : Fin 4) :=
  weight K i * alt (fun l => A i (x l)) (fun l => B i (x l)) (fun l => C i (x l))

def top (x : Row K) (i : Fin 4) := ![e x,e x,a1 x,b1 x] i
def mid (x : Row K) (i : Fin 4) := ![a1 x - b2 x,-a3 x,a2 x,b2 x] i
def bot (x : Row K) (i : Fin 4) := ![b1 x+a2 x,b3 x,a3 x+(30:K) • e x,b3 x+(3:K)⁻¹ • e x] i

lemma cases4 (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega

lemma scale_rows {x : Row K} (h : nz x) (i : Fin 4) :
    (fun l => A i (x l) * e x l) = top x i ∧
    (fun l => B i (x l) * e x l) = mid x i ∧
    (fun l => C i (x l) * e x l) = bot x i := by
  refine ⟨?_,?_,?_⟩ <;> funext l <;> have q := h l <;>
    rcases cases4 i with rfl|rfl|rfl|rfl <;>
    simp [A,B,C,top,mid,bot,a1,a2,a3,b1,b2,b3,e,q] <;> (try field_simp) <;> ring

lemma columns (a b c x : Row K) :
    alt (fun l => a l * e x l) (fun l => b l * e x l) (fun l => c l * e x l) =
      alt a b c * (volume x)^3 := by
  simp only [alt,e,volume,Pi.pow_apply]
  ring

lemma scaled {x : Row K} (h : nz x) (i : Fin 4) :
    term x i * volume x ^ 3 = weight K i * alt (top x i) (mid x i) (bot x i) := by
  obtain ⟨a,b,c⟩ := scale_rows h i
  rw [term,mul_assoc,← columns,a,b,c]

lemma volume_ne {x : Row K} (h : nz x) : volume x ≠ 0 := mul_ne_zero (mul_ne_zero (h _) (h _)) (h _)

theorem normalized (d : (30:K) ≠ 0) (g : (3:K) ≠ 0) {x : Row K} (h : nz x) :
    (∑ i, term x i) = (vand x / volume x)^3 := by
  rw [div_pow,eq_div_iff (pow_ne_zero _ (volume_ne h)),sum_mul,four_wedges d g]
  simp only [scaled h,Fin.sum_univ_succ]
  change 1 * alt (e x) (a1 x - b2 x) (b1 x + a2 x) + (1 * alt (e x) (-a3 x) (b3 x) +
    (-(30:K)⁻¹ * alt (a1 x) (a2 x) (a3 x+(30:K) • e x) +
    (-3 * alt (b1 x) (b2 x) (b3 x+(3:K)⁻¹ • e x) + 0))) = _
  rw [four,neg2]
  ring

end
end Heal.Split

/-! ## Alphabet -/

namespace Heal.Split
noncomputable section
open Finset Polynomial
variable {K : Type} [Field K] {r : ℕ} [hp : Fact r.Prime]

def aRatio (z : K) := -(z^3)⁻¹-(z^2)⁻¹

structure Alphabet (S : Finset K) : Prop where
  nonzero : 0 ∉ S
  a : Set.InjOn (aRatio (K:=K)) S
  fifth : Set.InjOn (fun z : K => z^5) S
  sixth : Set.InjOn (fun z : K => z^6) S

lemma a_cubic (z : K) (h : z ≠ 0) : aRatio z * z^3 + z + 1 = 0 := by
  unfold aRatio
  field_simp
  ring

lemma a_bound [DecidableEq K] (S : Finset K) (q : 0 ∉ S) (a : K) :
    (S.filter fun z => aRatio z = a).card ≤ 3 := by
  let P : K[X] := Polynomial.C a * X^3 + X + 1
  have u : P ≠ 0 := by
    intro e
    have d := congrArg (eval 0) e
    simp [P] at d
  have h : P.natDegree ≤ 3 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      simp
    simp
  have s : (S.filter fun t => aRatio t = a) ⊆ P.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset,mem_roots u]
    unfold P IsRoot
    obtain ⟨d,e⟩ := mem_filter.mp ht
    rw [eval_add,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_C,← e]
    exact a_cubic t (fun g => q (g ▸ d))
  exact (card_le_card s).trans ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans h))

lemma power_bound [DecidableEq K] (P : Finset K) (a : K) (n : ℕ) (v : n ≠ 0) :
    (P.filter fun t => t^n = a).card ≤ n := by
  let f : K[X] := X^n-Polynomial.C a
  have h : f.natDegree = n := natDegree_X_pow_sub_C
  have u : f ≠ 0 := fun e => v (by rw [← h,e,natDegree_zero])
  have s : (P.filter fun t => t^n = a) ⊆ f.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset,mem_roots u]
    unfold f IsRoot
    rw [eval_sub,eval_pow,eval_X,eval_C,← (mem_filter.mp ht).2,sub_self]
  exact (card_le_card s).trans ((Multiset.toFinset_card_le _).trans ((card_roots' f).trans_eq h))

lemma representatives {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    ∃ T ⊆ S, Set.InjOn f T ∧ S.image f = T.image f := by
  classical
  let V := S.powerset.filter fun T : Finset α => Set.InjOn f T
  have h : V.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun x hx => by simp at hx⟩⟩
  obtain ⟨T,m,u⟩ := exists_max_image V card h
  obtain ⟨s,i⟩ := mem_filter.mp m
  have b := mem_powerset.mp s
  refine ⟨T,b,i,Subset.antisymm ?_ (image_mono f b)⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  by_contra k
  have ne : x ∉ T := fun h => k (mem_image_of_mem f h)
  have l : Set.InjOn f (↑(insert x T) : Set α) := by
    intro a ha0 b hb0 q
    rcases mem_insert.mp ha0 with rfl|ha
    · rcases mem_insert.mp hb0 with rfl|hb
      · rfl
      · exact False.elim (k (mem_image.mpr ⟨b,hb,q.symm⟩))
    rcases mem_insert.mp hb0 with rfl|hb
    · exact False.elim (k (mem_image.mpr ⟨a,ha,q⟩))
    exact i ha hb q
  have g := u (insert x T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx b),l⟩)
  simp [ne] at g


omit [Field K] in
lemma thin [DecidableEq K] (P : Finset K) (f : K → K) (n : ℕ)
    (h : ∀ a, (P.filter fun z => f z = a).card ≤ n) :
    ∃ S ⊆ P, Set.InjOn f S ∧ P.card ≤ n*S.card := by
  obtain ⟨S,a,e,q⟩ := representatives P f
  have d := card_le_mul_card_image (f:=f) P n (fun y _ => h y)
  rw [q,card_image_of_injOn e] at d
  exact ⟨S,a,e,d⟩

theorem alphabet_exists (r : ℕ) [Fact r.Prime] :
    ∃ S : Finset (ZMod r), Alphabet S ∧ r-1 ≤ 90*S.card := by
  let P := (univ : Finset (ZMod r)).erase 0
  have z : 0 ∉ P := by simp [P]
  have c : P.card = r-1 := by simp [P,ZMod.card]
  obtain ⟨T,d,i,t⟩ := thin P aRatio 3 (a_bound P z)
  obtain ⟨U,e,j,u⟩ := thin T (fun a => a^5) 5 (fun a => power_bound T a 5 (by decide))
  obtain ⟨S,g,k,v⟩ := thin U (fun a => a^6) 6 (fun a => power_bound U a 6 (by decide))
  refine ⟨S,⟨fun h => z (d (e (g h))),i.mono ?_,j.mono ?_,k⟩,by omega⟩
  · exact fun _ h => e (g h)
  exact fun _ h => g h

end
end Heal.Split

/-! ## Separation -/

namespace Heal.Split
variable {K : Type} [Field K] {S : Finset K} {x y : K}

lemma Alphabet.nz (s : Alphabet S) (h : x ∈ S) : x ≠ 0 := fun e => s.nonzero (e ▸ h)

lemma Alphabet.cube (s : Alphabet S) (a : x ∈ S) (b : y ∈ S) (e : x^3 = y^3) : x = y := by
  apply s.sixth a b
  change x^6 = y^6
  rw [show 6 = 3*2 from rfl,pow_mul,pow_mul,e]

lemma A_ne (i : Fin 4) (h : x ≠ 0) : A i x ≠ 0 := by
  rcases cases4 i with rfl|rfl|rfl|rfl <;> simp [A,h]

lemma A_injective (s : Alphabet S) (i : Fin 4) (g : 2 ≤ i.val)
    (a : x ∈ S) (b : y ∈ S) (e : A i x = A i y) : x=y := by
  apply s.cube a b
  rcases cases4 i with rfl|rfl|rfl|rfl <;> first | (exfalso;exact (by decide : ¬ 2 ≤ (0:Fin 4).val) g) | (exfalso;exact (by decide : ¬ 2 ≤ (1:Fin 4).val) g) | simpa [A] using e

lemma ratio_sep (s : Alphabet S) (t : (30:K) ≠ 0) (i : Fin 4)
    (a : x ∈ S) (b : y ∈ S) (q : A i x * B i y - A i y * B i x = 0) : x = y := by
  have p := s.nz a
  have u := s.nz b
  rcases cases4 i with rfl|rfl|rfl|rfl
  · apply s.a a b
    simpa [A,B,aRatio] using (sub_eq_zero.mp q).symm
  · have v : (15:K) ≠ 0 := fun m => t (by linear_combination 2*m)
    apply mul_left_cancel₀ v
    simpa [A,B] using (sub_eq_zero.mp q).symm
  · have v : (6:K) ≠ 0 := fun m => t (by linear_combination 5*m)
    apply s.fifth a b
    have g : 6*(x^5-y^5) = 0 := by
      simp only [A,B,Matrix.cons_val_two] at q
      change -(x^3)⁻¹ * (6*y^2) - -(y^3)⁻¹ * (6*x^2) = 0 at q
      field_simp at q
      linear_combination q
    exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left v)
  apply s.fifth a b
  change x^3*(y^2)⁻¹ - y^3*(x^2)⁻¹ = 0 at q
  field_simp at q
  linear_combination q

end Heal.Split

/-! ## Sites -/

namespace Heal.Split
noncomputable section
open Finset
abbrev Site := Fin 7
abbrev Point (K : Type) := K × K

def side (j : Site) : Bool := decide (3 ≤ j.val)
def idx (j : Site) : Fin 4 := ![0,1,2,0,1,2,3] j
variable {K : Type}
def coord (j : Site) (p : Point K) := if side j then p.2 else p.1
def xs (p : Row (Point K)) := fun i => (p i).1
def ys (p : Row (Point K)) := fun i => (p i).2
def Grid (S : Finset K) (p : Point K) := p.1 ∈ S ∧ p.2 ∈ S

lemma Grid.atSite {S : Finset K} {p : Point K} (h : Grid S p) (j : Site) : coord j p ∈ S := by
  unfold coord
  split
  · exact h.2
  exact h.1

variable [Field K] {μ : K} {p : Row (Point K)}
def factor (μ : K) (j : Site) : K := if side j then μ else 1
def coeff (μ : K) (j : Site) := factor μ j * weight K (idx j)
def piece (μ : K) (p : Row (Point K)) (j : Site) :=
  factor μ j * term (fun l => coord j (p l)) (idx j)
def atR (p : Row (Point K)) := -term (xs p) 3
def score (μ : K) (p : Row (Point K)) :=
  (vand (xs p) / volume (xs p))^3 + μ * (vand (ys p) / volume (ys p))^3

theorem pieces (μ : K) (d : (30:K) ≠ 0) (g : (3:K) ≠ 0)
    (u : nz (xs p)) (v : nz (ys p)) :
    (∑ j, piece μ p j) - atR p = score μ p := by
  rw [score,← normalized d g u,← normalized d g v]
  simp only [Fin.sum_univ_succ]
  change 1*term (xs p) 0 + (1*term (xs p) 1 + (1*term (xs p) 2 + (μ*term (ys p) 0 +
    (μ*term (ys p) 1 + (μ*term (ys p) 2 + (μ*term (ys p) 3 + 0)))))) - -term (xs p) 3 =
      term (xs p) 0 + (term (xs p) 1 + (term (xs p) 2 + (term (xs p) 3 + 0))) +
      μ * (term (ys p) 0 + (term (ys p) 1 + (term (ys p) 2 + (term (ys p) 3 + 0))))
  ring

theorem score_zero (n : ∀ c, c^3 ≠ μ) (u : nz (xs p)) (v : nz (ys p)) :
    score μ p = 0 ↔ vand (xs p) = 0 ∧ vand (ys p) = 0 := by
  rw [score,two_cubes n]
  simp [div_eq_zero_iff,volume_ne u,volume_ne v]

theorem score_iff (n : ∀ c, c^3 ≠ μ) (u : nz (xs p)) (v : nz (ys p)) :
    score μ p = 0 ↔ Repeated (xs p) (ys p) ∨ Corner (xs p) (ys p) := by
  rw [score_zero n u v,← zero_iff n,W,two_cubes n]

end
end Heal.Split

/-! ## Primes -/

namespace Heal.Split
open Finset
def flat (j : Site) := (idx j).val < 2
instance (j : Site) : Decidable (flat j) := inferInstanceAs (Decidable ((idx j).val < 2))
def slots (j : Site) (m : ℕ) := if flat j then 1 else m
def height (r : ℕ) (j : Site) (m : ℕ) := if flat j then 1 else r*m
def scale (r : ℕ) (j : Site) (m : ℕ) := height r j m * (r*m)^2

structure Params (r : ℕ) where
  m : Site → ℕ
  P : Site → ℕ
  pos : ∀ j, 0 < m j
  prime : ∀ j, (P j).Prime
  inj : Function.Injective P
  large : 30 < r
  bigger : ∀ j, r < P j
  lower : ∀ j, 180 * scale r j (m j) < P j

namespace Params
variable {r : ℕ} (s : Params r)
def L := ∏ j, s.P j
def h := r*s.L
def co (j : Site) := ∏ i ∈ univ.erase j, s.P i

lemma Lpos : 0 < s.L := prod_pos fun j _ => (s.prime j).pos
lemma copos (j : Site) : 0 < s.co j := prod_pos fun i _ => (s.prime i).pos
lemma product (j : Site) : s.P j * s.co j = s.L :=
  mul_prod_erase _ _ (mem_univ _)

lemma vanish (i j : Site) (d : i ≠ j) : (s.co i : ZMod (s.P j)) = 0 :=
  (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_prod_of_mem _ (mem_erase.mpr ⟨d.symm,mem_univ _⟩))

lemma p_nonzero {p q : ℕ} (a : p.Prime) (b : q.Prime) (e : p ≠ q) : (q : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_zmod_eq_zero_iff_dvd,← a.coprime_iff_not_dvd]
  exact (Nat.coprime_primes a b).mpr e

lemma own (j : Site) : (s.co j : ZMod (s.P j)) ≠ 0 := by
  letI : Fact (s.P j).Prime := ⟨s.prime j⟩
  rw [co,Nat.cast_prod]
  exact prod_ne_zero_iff.mpr fun i hi =>
    p_nonzero (s.prime _) (s.prime _) (fun e => (mem_erase.mp hi).1 (s.inj e.symm))

variable [hr : Fact r.Prime]

lemma away (j : Site) : (s.co j : ZMod r) ≠ 0 := by
  rw [co,Nat.cast_prod]
  exact prod_ne_zero_iff.mpr fun i _ => p_nonzero hr.out (s.prime _) (s.bigger i).ne

lemma Laway : (s.L : ZMod r) ≠ 0 := by
  rw [L,Nat.cast_prod]
  exact prod_ne_zero_iff.mpr fun i _ => p_nonzero hr.out (s.prime _) (s.bigger i).ne

omit hr in
lemma Ldvd {z : ℤ} (v : ∀ j, (s.P j:ℤ) ∣ z) : (s.L:ℤ) ∣ z := by
  rw [L,Nat.cast_prod]
  exact Fintype.prod_dvd_of_coprime (fun i j t =>
    ((Nat.coprime_primes (s.prime i) (s.prime j)).mpr (s.inj.ne t)).isCoprime) v

lemma large_ne (k : ℕ) (a : 0 < k) (d : k ≤ 30) (b : 30 < r) : (k:ZMod r) ≠ 0 :=
  fun e => (not_le.mpr (d.trans_lt b) (Nat.le_of_dvd a ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp e)))

include s in
lemma thirty : (30:ZMod r) ≠ 0 := by exact_mod_cast large_ne 30 (by decide) le_rfl s.large
include s in
lemma three : (3:ZMod r) ≠ 0 := by exact_mod_cast large_ne 3 (by decide) (by decide) s.large

end Params
end Heal.Split

/-! ## CRT -/

namespace Heal.Split
open Finset

lemma short_multiple {a k : ℤ} (v : k ∣ a) (u : |a| < k) : a=0 := by
  obtain ⟨n,rfl⟩ := v
  have h : 0 < k := (abs_nonneg _).trans_lt u
  by_cases q : n=0
  · rw [q,mul_zero]
  rw [abs_mul,abs_of_pos h] at u
  exact False.elim (not_le.mpr u (le_mul_of_one_le_right h.le (show 1 ≤ |n| from abs_pos.mpr q)))


namespace Params
variable {r : ℕ} (s : Params r)

def signed (J : Site → ℤ) := ∑ j, (s.co j:ℤ) * J j

lemma signed_mod (J : Site → ℤ) (j : Site) :
    (s.signed J : ZMod (s.P j)) = (s.co j:ZMod (s.P j)) * (J j : ZMod (s.P j)) := by
  rw [signed,Int.cast_sum,sum_eq_single j]
  · simp
  · intro i _ e
    rw [Int.cast_mul,Int.cast_natCast,s.vanish i j e,zero_mul]
  simp

lemma signed_size {J : Site → ℤ} (u : ∀ j, 30*|J j| < (s.P j:ℤ)) :
    4 * |s.signed J| < (s.L:ℤ) := by
  have p := s.Lpos
  have v : 30 * |s.signed J| ≤ 7 * (s.L:ℤ) := by
    unfold signed
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by decide : (0:ℤ) ≤ 30)).trans
    rw [mul_sum]
    calc
      _ ≤ ∑ _ : Site, (s.L:ℤ) := sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),← s.product i,Nat.cast_mul]
        nlinarith [mul_le_mul_of_nonneg_right (u i).le (Int.natCast_nonneg (s.co i))]
      _ = _ := by simp [nsmul_eq_mul,Site]
  omega

theorem unique_signed {J : Site → ℤ} {v : ℤ} (u : ∀ j, 30*|J j| < (s.P j:ℤ))
    (d : 2*|v| ≤ (s.L:ℤ))
    (c : ∀ j, (v : ZMod (s.P j)) = (s.co j:ZMod (s.P j)) * (J j : ZMod (s.P j))) :
    v = s.signed J := by
  apply sub_eq_zero.mp
  apply short_multiple (k:=(s.L:ℤ))
  · exact s.Ldvd fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp
      ((s.signed_mod J j).trans (c j).symm)
  apply (abs_sub _ _).trans_lt
  have := s.signed_size u
  omega

variable [hr : Fact r.Prime]

/-- Integer representative for any prescribed residue at r and any seven ordinary residues. -/
theorem combine (a : ZMod r) (b : (j : Site) → ZMod (s.P j)) :
    ∃ z : ℤ, (z : ZMod r) = a ∧ ∀ j, (z : ZMod (s.P j)) = b j := by
  letI (j : Site) : Fact (s.P j).Prime := ⟨s.prime j⟩
  let J : Site → ℤ := fun j => (b j / (s.co j : ZMod (s.P j))).val
  let d : ZMod r := (a - (s.signed J:ZMod r)) / s.L
  refine ⟨s.signed J + (d.val:ℤ)*s.L,?_,?_⟩
  · simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,d]
    rw [div_mul_cancel₀ _ s.Laway]
    ring
  intro j
  have l : (s.L : ZMod (s.P j)) = 0 := by
    rw [← s.product j,Nat.cast_mul,ZMod.natCast_self,zero_mul]
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,l,mul_zero,add_zero,s.signed_mod]
  unfold J
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,mul_div_cancel₀ _ (s.own j)]

end Params
end Heal.Split

/-! ## Transform -/

namespace Heal.Split
variable {K : Type}

structure Col (K : Type) where
  a : K
  u : K
  v : K

def det [CommRing K] (X : Row (Col K)) := alt (fun i => (X i).a) (fun i => (X i).u) (fun i => (X i).v)
def cast (p : ℕ) (x : Col ℤ) : Col (ZMod p) := ⟨x.a,x.u,x.v⟩

lemma det_cast (p : ℕ) (X : Row (Col ℤ)) :
    ((det X : ℤ) : ZMod p) = det (fun i => cast p (X i)) := by
  simp [cast,det,alt]

def dep [CommRing K] (x y : Col K) := x.a*y.u - y.a*x.u = 0 ∧ x.a*y.v - y.a*x.v = 0

def stretch [CommRing K] (z : K) (x : Col K) : Col K := ⟨x.a,x.u,z*x.v⟩

lemma det_stretch [CommRing K] (z : K) (X : Row (Col K)) :
    det (fun i => stretch z (X i)) = z * det X := by
  exact smul3 z (fun i => (X i).a) (fun i => (X i).u) (fun i => (X i).v)

structure Aff (K : Type) [Field K] where
  s : K
  t : K
  u : K
  v : K
  b : K
  c : K
  unit : s*v - t*u = 1

variable [Field K]
def Aff.identity (K : Type) [Field K] : Aff K := ⟨1,0,0,1,0,0,by simp⟩
def Aff.act (T : Aff K) (x : Col K) : Col K :=
  ⟨x.a,T.s*x.u+T.t*x.v+T.b*x.a,T.u*x.u+T.v*x.v+T.c*x.a⟩

lemma Aff.alt_act (T : Aff K) (a b c : Row K) :
    alt a (T.s • b + T.t • c + T.b • a) (T.u • b + T.v • c + T.c • a) = alt a b c := by
  simp only [add2,add3,smul2,smul3,eq12,eq13,eq23]
  rw [swap23 a b c]
  linear_combination alt a b c * T.unit

lemma Aff.det_act (T : Aff K) (X : Row (Col K)) :
    det (fun i => T.act (X i)) = det X := by
  exact T.alt_act (fun i => (X i).a) (fun i => (X i).u) (fun i => (X i).v)

lemma Aff.minor (T : Aff K) (x y : Col K) (e : dep (T.act x) (T.act y)) :
    x.a*y.u-y.a*x.u = 0 := by
  obtain ⟨p,q⟩ := e
  unfold act at p q
  dsimp at p q
  linear_combination T.v*p - T.t*q - (x.a*y.u-y.a*x.u) * T.unit

end Heal.Split

/-! ## Motion -/

namespace Heal.Split
variable {K : Type} [Field K]

/-- The only property needed of the shared transformations for the signed determinant. -/
structure Motion (K : Type) [Field K] where
  act : Col K → Col K
  preserves : ∀ X : Row (Col K), det (fun i => act (X i)) = det X

def Aff.motion (T : Aff K) : Motion K := ⟨T.act,T.det_act⟩

/-- A matrix given by its columns. -/
def apply3 (G : Row (Col K)) (x : Col K) : Col K :=
  ⟨(G 0).a*x.a + (G 1).a*x.u + (G 2).a*x.v,
   (G 0).u*x.a + (G 1).u*x.u + (G 2).u*x.v,
   (G 0).v*x.a + (G 1).v*x.u + (G 2).v*x.v⟩

lemma alt_mul3 (a b c : Row K) (A B C : Col K) :
    alt (A.a • a+B.a • b+C.a • c) (A.u • a+B.u • b+C.u • c) (A.v • a+B.v • b+C.v • c) =
      det ![A,B,C] * alt a b c := by
  simp only [add1,add2,add3,smul1,smul2,smul3,eq12,eq13,eq23,mul_zero,zero_add,add_zero]
  rw [swap23 a b c,swap12 a b c,swap13 a b c,cyc1 a b c,cyc2 a b c]
  change _ = (A.a*(B.u*C.v-C.u*B.v) + B.a*(C.u*A.v-A.u*C.v) +
    C.a*(A.u*B.v-B.u*A.v))*alt a b c
  ring

lemma det_apply3 (G X : Row (Col K)) :
    det (fun i => apply3 G (X i)) = det G * det X :=
  alt_mul3 (fun i => (X i).a) (fun i => (X i).u) (fun i => (X i).v) (G 0) (G 1) (G 2)

def sl3 (G : Row (Col K)) (e : det G = 1) : Motion K :=
  ⟨apply3 G,fun X => by rw [det_apply3,e,one_mul]⟩

end Heal.Split

/-! ## Lift -/

namespace Heal.Split
noncomputable section
open Finset
variable {r : ℕ} [hr : Fact r.Prime]

structure Code (r : ℕ) [Fact r.Prime] where
  μ : ZMod r
  noncube : ∀ x, x^3 ≠ μ
  T : Site → Motion (ZMod r)
  fixed : ∀ j, flat j → ∀ x, ((T j).act x).a = x.a

def triple (i : Fin 4) (z κ : ZMod r) : Col (ZMod r) := ⟨A i z, B i z, κ * C i z⟩
def special (z : ZMod r) := triple 3 z (-weight (ZMod r) 3)

lemma det_triple (i : Fin 4) (x : Row (ZMod r)) (κ : ZMod r) :
    det (fun l => triple i (x l) κ) =
    κ * alt (fun l => A i (x l)) (fun l => B i (x l)) (fun l => C i (x l)) :=
  smul3 κ (fun l => A i (x l)) (fun l => B i (x l)) (fun l => C i (x l))

lemma det_special (p : Row (Point (ZMod r))) :
    det (fun i => special (p i).1) = atR p := by
  unfold special
  rw [det_triple,neg_mul]
  rfl

def lift (x : ZMod r) {m : ℕ} (d : Fin m) : ℤ := ↑(x.val+r*d.val)

lemma lift_cast (x : ZMod r) {m : ℕ} (d : Fin m) :
    (lift x d : ZMod r) = x := by
  simp [lift,ZMod.natCast_self]

omit hr in
lemma lift_pos (x : ZMod r) {m : ℕ} (d : Fin m) : 0 ≤ lift x d := Int.natCast_nonneg _

lemma lift_size (x : ZMod r) {m : ℕ} (d : Fin m) : |lift x d| < (r:ℤ)*m := by
  rw [abs_of_nonneg (lift_pos ..),lift]
  have u : x.val+r*d.val < r*m :=
    calc
      _ < r+r*d.val := Nat.add_lt_add_right x.val_lt _
      _ = r*(d.val+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ d.isLt
  exact_mod_cast u

namespace Params
variable (s : Params r) (t : Code r)
abbrev Digit (j : Site) := Fin (slots j (s.m j)) × Fin (s.m j) × Fin (s.m j)
abbrev Word := (j : Site) → s.Digit j
abbrev Noise := (j : Site) → Row (s.Digit j)

def localF (j : Site) (z : ZMod r) :=
  (t.T j).act (triple (idx j) z (coeff t.μ j / (s.co j : ZMod r)))

def raw (j : Site) (z : ZMod r) (d : s.Digit j) : Col ℤ :=
  let b := s.localF t j z
  ⟨lift b.a d.1, lift b.u d.2.1, lift b.v d.2.2⟩

def ordinary (j : Site) (z : ZMod r) (d : s.Digit j) :=
  stretch (s.co j : ZMod (s.P j)) (cast (s.P j) (s.raw t j z d))

def J (p : Row (Point (ZMod r))) (w : s.Noise) (j : Site) :=
  det (fun i => s.raw t j (coord j (p i)) (w j i))

lemma raw_cast (j : Site) (z : ZMod r) (d : s.Digit j) :
    cast r (s.raw t j z d) = s.localF t j z := by
  simp [cast,raw,lift_cast]

lemma J_cast (p : Row (Point (ZMod r))) (w : s.Noise) (j : Site) :
    (s.co j:ZMod r) * (s.J t p w j:ZMod r) = piece t.μ p j := by
  rw [J,det_cast]
  simp only [raw_cast,localF]
  rw [Motion.preserves,det_triple,← mul_assoc,mul_div_cancel₀ _ (s.away j),coeff,mul_assoc]
  rfl

lemma J_local (p : Row (Point (ZMod r))) (w : s.Noise) (j : Site) :
    det (fun i => s.ordinary t j (coord j (p i)) (w j i)) =
      (s.co j : ZMod (s.P j)) * (s.J t p w j : ZMod (s.P j)) := by
  unfold ordinary J
  rw [det_stretch,det_cast]

end Params
end
end Heal.Split

/-! ## Size -/

namespace Heal.Split

def Small (x : Row ℤ) (k : ℤ) : Prop := ∀ l, |x l| ≤ k

lemma Small.weaken {x : Row ℤ} {k m : ℤ} (a : Small x k) (h : k ≤ m) : Small x m :=
  fun i => (a i).trans h

lemma alt_size {a e c : Row ℤ} {A E C : ℤ} (u : Small a A) (v : Small e E) (w : Small c C) :
    |alt a e c| ≤ 6 * A * E * C := by
  have m (i j : Fin 3) : |e i * c j| ≤ E*C := by
    rw [abs_mul]
    exact mul_le_mul (v _) (w _) (abs_nonneg _) ((abs_nonneg _).trans (v i))
  have h (i j l : Fin 3) : |a i * (e j * c l - e l * c j)| ≤ A*(E*C+E*C) := by
    rw [abs_mul]
    apply mul_le_mul (u i) _ (abs_nonneg _) ((abs_nonneg _).trans (u i))
    rw [sub_eq_add_neg]
    exact (abs_add_le ..).trans (add_le_add (m j l) (by rw [abs_neg]; exact m l j))
  unfold alt
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add (h _ _ _) (h _ _ _))) (h _ _ _)).trans_eq (by ring))

namespace Params
variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r)

lemma A_fixed (j : Site) (h : flat j) (z : ZMod r) : A (idx j) z = 1 := by
  unfold flat at h
  have e : idx j = 0 ∨ idx j = 1 := by omega
  rcases e with e|e <;> simp [e,A]

lemma raw_fixed (j : Site) (h : flat j) (z : ZMod r) (d : s.Digit j) :
    (s.raw t j z d).a = 1 := by
  have a : d.1.val < 1 := d.1.isLt.trans_le (le_of_eq (if_pos h))
  have b : d.1.val = 0 := by omega
  have c := s.large
  simp only [raw,lift,localF,t.fixed j h,triple,A_fixed j h,b,mul_zero,add_zero,
    ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1 < r by omega),Nat.cast_one]

lemma raw_a (j : Site) (z : ZMod r) (d : s.Digit j) :
    |(s.raw t j z d).a| ≤ (height r j (s.m j):ℤ) := by
  unfold height
  split
  · rename_i h
    rw [s.raw_fixed t j h,abs_one,Nat.cast_one]
  rename_i h
  have l := lift_size (s.localF t j z).a d.1
  rw [Nat.cast_mul]
  exact l.le.trans_eq (by rw [slots,if_neg h])

lemma raw_u (j : Site) (z : ZMod r) (d : s.Digit j) :
    |(s.raw t j z d).u| < (r:ℤ) * s.m j := lift_size _ _
lemma raw_v (j : Site) (z : ZMod r) (d : s.Digit j) :
    |(s.raw t j z d).v| < (r:ℤ) * s.m j := lift_size _ _

lemma J_size (p : Row (Point (ZMod r))) (w : s.Noise) (j : Site) :
    30*|s.J t p w j| < (s.P j:ℤ) := by
  let X := fun i => s.raw t j (coord j (p i)) (w j i)
  have g : |s.J t p w j| ≤ 6 * (height r j (s.m j):ℤ) * (r*s.m j:ℤ) * (r*s.m j:ℤ) :=
    alt_size (a:=fun i => (X i).a) (e:=fun i => (X i).u) (c:=fun i => (X i).v)
      (fun i => s.raw_a t _ _ _) (fun i => (s.raw_u t _ _ _).le) (fun i => (s.raw_v t _ _ _).le)
  have b : 180 * (height r j (s.m j):ℤ) * ((r:ℤ)*s.m j)^2 < s.P j := by
    rw [mul_assoc]
    exact_mod_cast s.lower j
  linarith

end Params
end Heal.Split

/-! ## Source -/

namespace Heal.Split.Params
open Finset
noncomputable section
variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r)

def Fits (p : Point (ZMod r)) (w : s.Word) (x : Col ℤ) :=
  cast r x = special p.1 ∧ ∀ j, cast (s.P j) x = s.ordinary t j (coord j p) (w j)

theorem source_exists (p : Point (ZMod r)) (w : s.Word) :
    ∃ x, s.Fits t p w x := by
  let y := fun j => s.ordinary t j (coord j p) (w j)
  obtain ⟨a,a₀,a₁⟩ := s.combine (special p.1).a (fun j => (y j).a)
  obtain ⟨b,b₀,b₁⟩ := s.combine (special p.1).u (fun j => (y j).u)
  obtain ⟨c,c₀,c₁⟩ := s.combine (special p.1).v (fun j => (y j).v)
  refine ⟨⟨a,b,c⟩,?_,fun j => ?_⟩
  · simp only [cast,a₀,b₀,c₀]
  simp only [cast,a₁,b₁,c₁,y]

def source (p : Point (ZMod r)) (w : s.Word) : Col ℤ :=
  (s.source_exists t p w).choose

def matrix (p : Row (Point (ZMod r))) (w : s.Noise) : Row (Col ℤ) :=
  fun i => s.source t (p i) (fun j => w j i)

def Realizes (p : Row (Point (ZMod r))) (w : s.Noise) (X : Row (Col ℤ)) :=
  ∀ i, s.Fits t (p i) (fun j => w j i) (X i)

theorem realizes (p : Row (Point (ZMod r))) (w : s.Noise) :
    s.Realizes t p w (s.matrix t p w) := fun _ => (s.source_exists t _ _).choose_spec

def Window (X : Row (Col ℤ)) := ∃ v : ℤ, 2*|v| ≤ (s.L:ℤ) ∧ (s.h:ℤ) ∣ det X - v

lemma hdvd {x : ℤ} : (s.h:ℤ) ∣ x ↔ (r:ℤ) ∣ x ∧ ∀ j, (s.P j:ℤ) ∣ x := by
  rw [h,Nat.cast_mul]
  constructor
  · intro u
    refine ⟨dvd_of_mul_right_dvd u,fun j => ?_⟩
    have v := dvd_of_mul_left_dvd u
    rw [← s.product j,Nat.cast_mul] at v
    exact dvd_of_mul_right_dvd v
  rintro ⟨u,v⟩
  have c := hr.out.coprime_iff_not_dvd.mpr
    (fun d => s.Laway ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr d))
  exact c.isCoprime.mul_dvd u (s.Ldvd v)

variable {s t} {p : Row (Point (ZMod r))} {w : s.Noise} {X : Row (Col ℤ)}

lemma Realizes.rdet (f : s.Realizes t p w X) :
    ((det X:ℤ) : ZMod r) = atR p := by
  rw [det_cast,← det_special]
  exact congrArg det (funext fun i => (f i).1)

lemma Realizes.pdet (f : s.Realizes t p w X) (j : Site) :
    ((det X:ℤ) : ZMod (s.P j)) = (s.co j:ZMod (s.P j)) * (s.J t p w j:ZMod (s.P j)) := by
  rw [det_cast,← s.J_local]
  exact congrArg det (funext fun i => (f i).2 j)

lemma diff (u : nz (xs p)) (v : nz (ys p)) :
    (s.signed (s.J t p w) : ZMod r) - atR p = score t.μ p := by
  rw [← pieces _ s.thirty s.three u v,signed,Int.cast_sum]
  simp only [Int.cast_mul,Int.cast_natCast,J_cast]

theorem window_score (f : s.Realizes t p w X) (u : nz (xs p)) (v : nz (ys p)) :
    s.Window X ↔ score t.μ p = 0 := by
  rw [← diff (s:=s) (w:=w) u v,sub_eq_zero,← f.rdet,ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨d,e⟩ := s.hdvd.mp c
    have q : a = s.signed (s.J t p w) := s.unique_signed (s.J_size t p w) b
      (fun j => ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr (e j)).trans (f.pdet j))
    exact q ▸ d
  intro h
  refine ⟨s.signed (s.J t p w),?_,s.hdvd.mpr ⟨h,fun j => ?_⟩⟩
  · have := s.signed_size (s.J_size t p w)
    omega
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp
    ((s.signed_mod _ j).trans (f.pdet j).symm)

theorem window_iff (f : s.Realizes t p w X) (u : nz (xs p)) (v : nz (ys p)) :
    s.Window X ↔ Repeated (xs p) (ys p) ∨ Corner (xs p) (ys p) :=
  (window_score f u v).trans (score_iff t.noncube u v)

end
end Heal.Split.Params

/-! ## Parallel -/

namespace Heal.Split
variable {K : Type} [CommRing K]

def parallel (x y : Col K) := dep x y ∧ x.u*y.v - y.u*x.v = 0

lemma parallel_self (x : Col K) : parallel x x := by simp [parallel,dep]

lemma cross (x y z : Col K) : det ![x,y,z] =
    z.a * (x.u*y.v - y.u*x.v) - z.u * (x.a*y.v-y.a*x.v) + z.v*(x.a*y.u-y.a*x.u) := by
  change x.a*(y.u*z.v-z.u*y.v)+y.a*(z.u*x.v-x.u*z.v)+z.a*(x.u*y.v-y.u*x.v) = _
  ring

lemma parallel.det_zero {x y : Col K} (h : parallel x y) (z : Col K) : det ![x,y,z] = 0 := by
  rw [cross,h.1.1,h.1.2,h.2]
  ring

lemma parallel.unstretch {F : Type} [Field F] {z : F} (u : z ≠ 0) {x y : Col F}
    (h : parallel (stretch z x) (stretch z y)) : parallel x y := by
  refine ⟨⟨h.1.1,?_⟩,?_⟩ <;> apply (mul_eq_zero.mp (show z*_ = 0 from ?_)).resolve_left u
  · have g := h.1.2
    simp only [stretch] at g
    linear_combination g
  have g := h.2
  simp only [stretch] at g
  linear_combination g

lemma Motion.on_triples {F : Type} [Field F] (T : Motion F) (x y z : Col F) :
    det ![T.act x,T.act y,T.act z] = det ![x,y,z] := T.preserves ![x,y,z]

lemma Motion.minor {F : Type} [Field F] (T : Motion F) {x y : Col F}
    (e : parallel (T.act x) (T.act y)) : x.a*y.u - y.a*x.u = 0 := by
  have g := e.det_zero (T.act ⟨0,0,1⟩)
  rw [T.on_triples,cross] at g
  simpa using g

lemma Motion.nonzero {F : Type} [Field F] (T : Motion F) {x : Col F}
    (a : x.a ≠ 0) : T.act x ≠ ⟨0,0,0⟩ := by
  intro h
  have q : parallel (T.act x) (T.act ⟨0,1,0⟩) := by rw [h];simp [parallel,dep]
  exact a (by simpa using T.minor q)

def Prim (x : Col ℤ) := ∃ a b c : ℤ, a*x.a+b*x.u+c*x.v = 1
def Positive (x : Col ℤ) := 0 ≤ x.a ∧ 0 ≤ x.u ∧ 0 ≤ x.v

lemma Prim.factor {x y : Col ℤ} (p : Prim x) (e : parallel x y) :
    ∃ n : ℤ, y.a = n*x.a ∧ y.u = n*x.u ∧ y.v = n*x.v := by
  obtain ⟨a,b,c,g⟩ := p
  refine ⟨a*y.a+b*y.u+c*y.v,?_,?_,?_⟩
  · linear_combination -y.a*g - b*e.1.1 - c*e.1.2
  · linear_combination -y.u*g + a*e.1.1 - c*e.2
  linear_combination -y.v*g + a*e.1.2 + b*e.2

lemma Prim.eq_of_parallel {x y : Col ℤ} (p : Prim x) (q : Prim y) (u : Positive x) (v : Positive y)
    (e : parallel x y) : x = y := by
  obtain ⟨n,a,b,c⟩ := p.factor e
  obtain ⟨l,k,j,t⟩ := q
  have h : n ∣ 1 := ⟨l*x.a+k*x.u+j*x.v,by rw [← t,a,b,c];ring⟩
  have r := Int.isUnit_iff.mp (isUnit_of_dvd_one h)
  rcases r with r|r
  · rw [r,one_mul] at a b c
    cases x; cases y
    simp only [Col.mk.injEq]
    exact ⟨a.symm,b.symm,c.symm⟩
  rw [r,neg_one_mul] at a b c
  unfold Positive at u v
  rw [show y.a=0 by omega,show y.u=0 by omega,show y.v=0 by omega] at t
  simp at t

end Heal.Split

/-! ## Minor -/

namespace Heal.Split

lemma minor_small {x y z t D : ℤ} (u : |x| ≤ D) (v : |y| ≤ D) (w : |z| ≤ D) (a : |t| ≤ D) :
    |x*t-y*z| ≤ 2*D^2 := by
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul]
  have n := (abs_nonneg _).trans u
  exact (add_le_add (mul_le_mul u a (abs_nonneg _) n)
    (mul_le_mul v w (abs_nonneg _) n)).trans_eq (by ring)

lemma minor_cast {p : ℕ} {x y z t D : ℤ} (u : |x| ≤ D) (v : |y| ≤ D) (w : |z| ≤ D) (a : |t| ≤ D)
    (l : 2*D^2 < (p:ℤ)) (e : (x:ZMod p)*t-(y:ZMod p)*z=0) : x*t-y*z=0 := by
  apply short_multiple _ ((minor_small u v w a).trans_lt l)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  exact e

lemma cast_parallel (p : ℕ) {x y : Col ℤ} (e : parallel x y) : parallel (cast p x) (cast p y) := by
  obtain ⟨⟨u,v⟩,w⟩ := e
  simp only [parallel,dep,cast,← Int.cast_mul,← Int.cast_sub,u,v,w,Int.cast_zero,and_self]

namespace Params
variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r)
omit hr in
lemma rmpos (j : Site) : 0 < r*s.m j := Nat.mul_pos (by have := s.large; omega) (s.pos _)

omit hr in
lemma minor_bound (j : Site) : 2*((r:ℤ)*s.m j)^2 < (s.P j:ℤ) := by
  have e : 0 < height r j (s.m j) := by unfold height;split;exact Nat.one_pos;exact s.rmpos _
  have q : 2*(r*s.m j)^2 < s.P j := by
    apply lt_of_le_of_lt _ (s.lower j)
    rw [scale,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast q

lemma raw_le (j : Site) (x : ZMod r) (d : s.Digit j) : |(s.raw t j x d).a| ≤ (r:ℤ) * s.m j := by
  apply (s.raw_a t _ _ _).trans
  have b : height r j (s.m j) ≤ r*s.m j := by
    unfold height
    split
    · exact s.rmpos j
    exact le_rfl
  exact_mod_cast b

lemma raw_positive (j : Site) (x : ZMod r) (d : s.Digit j) : Positive (s.raw t j x d) :=
  ⟨lift_pos ..,lift_pos ..,lift_pos ..⟩

variable {s t} {j : Site} {x y : ZMod r} {d e : s.Digit j}

theorem parallel_raw (h : parallel (s.ordinary t j x d) (s.ordinary t j y e)) :
    parallel (s.raw t j x d) (s.raw t j y e) := by
  letI : Fact (s.P j).Prime := ⟨s.prime j⟩
  obtain ⟨⟨a,b⟩,c⟩ := parallel.unstretch (s.own j) h
  exact ⟨⟨minor_cast (s.raw_le t _ x d) (s.raw_le t _ y e) (s.raw_u t _ x d).le
      (s.raw_u t _ y e).le (s.minor_bound _) a,
    minor_cast (s.raw_le t _ x d) (s.raw_le t _ y e) (s.raw_v t _ x d).le
      (s.raw_v t _ y e).le (s.minor_bound _) b⟩,
    minor_cast (s.raw_u t _ x d).le (s.raw_u t _ y e).le (s.raw_v t _ x d).le
      (s.raw_v t _ y e).le (s.minor_bound _) c⟩

theorem parallel_coord {S : Finset (ZMod r)} (a : Alphabet S) (u : x ∈ S) (v : y ∈ S)
    (h : parallel (s.ordinary t j x d) (s.ordinary t j y e)) : x = y := by
  have g := cast_parallel r (parallel_raw h)
  rw [raw_cast,raw_cast,localF,localF] at g
  exact ratio_sep a s.thirty (idx j) u v ((t.T j).minor g)

end Params
end Heal.Split

/-! ## Recover -/

namespace Heal.Split
variable {r : ℕ} [hr : Fact r.Prime] {m : ℕ}

lemma lift_inj (z : ZMod r) (d e : Fin m) (h : lift z d = lift z e) : d = e := by
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left hr.out.pos (Nat.add_left_cancel (Int.ofNat_inj.mp h))

lemma small_inj {p : ℕ} {D x y : ℤ} (d : 1 ≤ D) (u : |x| ≤ D) (v : |y| ≤ D)
    (l : 2*D^2 < (p:ℤ)) (h : (x:ZMod p) = (y:ZMod p)) : x = y := by
  apply sub_eq_zero.mp
  apply short_multiple ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h.symm)
  exact (abs_sub ..).trans_lt ((show |x|+|y| ≤ 2*D^2 by nlinarith).trans_lt l)

lemma special_parallel {S : Finset (ZMod r)} (t : (30:ZMod r) ≠ 0) (a : Alphabet S)
    {x y : ZMod r} (u : x ∈ S) (v : y ∈ S) (e : parallel (special x) (special y)) : x = y :=
  ratio_sep a t 3 u v e.1.1

namespace Params
variable (s : Params r) (t : Code r)

omit hr in
lemma rmge (j : Site) : 1 ≤ (r:ℤ) * s.m j := by exact_mod_cast s.rmpos j

omit hr in
lemma strip (j : Site) {b c : Col (ZMod (s.P j))}
    (e : stretch (s.co j:ZMod (s.P j)) b = stretch (s.co j:ZMod (s.P j)) c) : b = c := by
  letI : Fact (s.P j).Prime := ⟨s.prime j⟩
  cases b; cases c
  simp only [stretch,Col.mk.injEq] at e ⊢
  exact ⟨e.1,e.2.1,mul_left_cancel₀ (s.own j) e.2.2⟩

lemma ordinary_ne (j : Site) {x : ZMod r} (u : x ≠ 0) (d : s.Digit j) :
    s.ordinary t j x d ≠ ⟨0,0,0⟩ := by
  intro e
  have b : cast (s.P j) (s.raw t j x d) = ⟨0,0,0⟩ :=
    s.strip j (e.trans (by simp [stretch]))
  simp only [cast,Col.mk.injEq] at b
  have g {a : ℤ} (v : |a| ≤ (r:ℤ) * s.m j) (c : (a:ZMod (s.P j)) = 0) : a=0 :=
    small_inj (s.rmge j) v (by rw [abs_zero];exact (by linarith [s.rmge j])) (s.minor_bound _)
      (by simpa using c)
  have h : cast r (s.raw t j x d) = ⟨0,0,0⟩ := by
    simp [cast,g (s.raw_le t j x d) b.1,g (s.raw_u t j x d).le b.2.1,g (s.raw_v t j x d).le b.2.2]
  rw [raw_cast,localF] at h
  exact (t.T j).nonzero (A_ne (idx j) u) h

variable {s t} {j : Site} {x y : ZMod r} {d e : s.Digit j}

lemma recover_digits (h : s.raw t j x d = s.raw t j x e) : d = e := by
  simp only [raw,Col.mk.injEq] at h
  exact Prod.ext (lift_inj _ _ _ h.1) (Prod.ext (lift_inj _ _ _ h.2.1) (lift_inj _ _ _ h.2.2))

theorem recover {S : Finset (ZMod r)} (a : Alphabet S) (u : x ∈ S) (v : y ∈ S)
    (h : s.ordinary t j x d = s.ordinary t j y e) : x=y ∧ d=e := by
  have b : x=y := parallel_coord a u v (show parallel (s.ordinary t j x d)
    (s.ordinary t j y e) by rw [h];exact parallel_self _)
  subst y
  have g := s.strip j h
  simp only [cast,Col.mk.injEq] at g
  refine ⟨rfl,recover_digits (s:=s) (t:=t) (j:=j) (x:=x) ?_⟩
  exact (show ∀ a b : Col ℤ, a.a=b.a → a.u=b.u → a.v=b.v → a=b by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp; exact fun u v w => ⟨u,v,w⟩) _ _
    (small_inj (s.rmge j) (s.raw_le t _ _ _) (s.raw_le t _ _ _) (s.minor_bound _) g.1)
    (small_inj (s.rmge j) (s.raw_u t _ _ _).le (s.raw_u t _ _ _).le (s.minor_bound _) g.2.1)
    (small_inj (s.rmge j) (s.raw_v t _ _ _).le (s.raw_v t _ _ _).le (s.minor_bound _) g.2.2)

theorem admissible_pair {S : Finset (ZMod r)} (a : Alphabet S) (u : x ∈ S) (v : y ∈ S)
    (p : Prim (s.raw t j x d)) (q : Prim (s.raw t j y e)) :
    parallel (s.ordinary t j x d) (s.ordinary t j y e) ↔ x=y ∧ d=e := by
  constructor
  · intro h
    have k := parallel_coord a u v h
    subst y
    exact ⟨rfl,recover_digits (p.eq_of_parallel q (s.raw_positive t _ _ _)
      (s.raw_positive t _ _ _) (parallel_raw h))⟩
  rintro ⟨rfl,rfl⟩
  exact parallel_self _

end Params
end Heal.Split

/-! ## Distinct -/

namespace Heal.Split
open Finset
variable {r : ℕ} [hr : Fact r.Prime]

lemma descend {m n : ℕ} (e : m ∣ n) {x y : Col ℤ} (g : cast n x = cast n y) :
    cast m x = cast m y := by
  simp only [cast,Col.mk.injEq,ZMod.intCast_eq_intCast_iff_dvd_sub] at g ⊢
  have u : (m:ℤ) ∣ (n:ℤ) := by exact_mod_cast e
  exact ⟨u.trans g.1,u.trans g.2.1,u.trans g.2.2⟩

namespace Params
variable (s : Params r) (t : Code r)

def Admissible (p : Point (ZMod r)) (w : s.Word) :=
  ∀ j, Prim (s.raw t j (coord j p) (w j))

lemma auto_flat (j : Site) (a : flat j) (z : ZMod r) (d : s.Digit j) :
    Prim (s.raw t j z d) := ⟨1,0,0,by rw [s.raw_fixed t j a]; ring⟩

omit hr in
lemma local_dvd (j : Site) : s.P j ∣ s.h := by
  rw [h,← s.product j]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

variable {s t} {S : Finset (ZMod r)}
theorem column_recovery (a : Alphabet S) {p q : Point (ZMod r)} (u : Grid S p) (v : Grid S q)
    {w z : s.Word} {x y : Col ℤ} (f : s.Fits t p w x) (g : s.Fits t q z y)
    (e : cast s.h x = cast s.h y) : p=q ∧ w=z := by
  have d (j : Site) : coord j p = coord j q ∧ w j = z j :=
    recover a (u.atSite j) (v.atSite j) ((f.2 j).symm.trans
      ((descend (s.local_dvd j) e).trans (g.2 j)))
  exact ⟨Prod.ext (d 0).1 (d 3).1,funext fun j => (d j).2⟩

variable (s t S)
abbrev Key := (S × S) × s.Word
noncomputable def encode (k : s.Key S) := cast s.h (s.source t (k.1.1.val,k.1.2.val) k.2)

theorem injective (a : Alphabet S) : Function.Injective (s.encode t S) := by
  rintro ⟨⟨x,y⟩,w⟩ ⟨⟨u,v⟩,z⟩ e
  obtain ⟨p,q⟩ := column_recovery a (p:=(x.val,y.val)) (q:=(u.val,v.val))
    ⟨x.property,y.property⟩ ⟨u.property,v.property⟩
    (s.source_exists t _ w).choose_spec (s.source_exists t _ z).choose_spec e
  exact Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst p))
    (Subtype.ext (congrArg Prod.snd p))) q

def F := ∏ j, (slots j (s.m j) * (s.m j)^2)
omit hr in
lemma card_word : Fintype.card s.Word = s.F := by
  simp [Word,Digit,F,Fintype.card_pi,pow_two]

open scoped Classical in
theorem card_sources (a : Alphabet S) :
    Fintype.card (Set.range (s.encode t S)) = S.card^2*s.F := by
  classical
  rw [Set.card_range_of_injective (s.injective t S a)]
  simp [Key,s.card_word,pow_two]

end Params
end Heal.Split

/-! ## Choose -/

namespace Heal.Split
open Finset

lemma choices (n : ℕ) (e : 0 < n) :
    ∃ S : Finset ℕ, S.card = 7 ∧ ∀ p ∈ S, p.Prime ∧ n < p ∧ p ≤ 128*n := by
  suffices a : ∀ k : ℕ, ∃ S : Finset ℕ, S.card = k ∧ ∀ p ∈ S, p.Prime ∧ n < p ∧ p ≤ 2^k*n from a 7
  intro k
  induction k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,h,u⟩ := ih
    obtain ⟨p,hp,q,v⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k*n) (by positivity)
    have g : p ∉ S := fun i => (not_le.mpr q) (u p i).2.2
    refine ⟨insert p S,by rw [card_insert_of_not_mem g,h],?_⟩
    intro t ht
    rw [pow_succ',mul_assoc]
    rcases mem_insert.mp ht with rfl|b
    · exact ⟨hp,lt_of_le_of_lt (Nat.le_mul_of_pos_left n (by positivity)) q,v⟩
    obtain ⟨a,b,c⟩ := u t b
    exact ⟨a,b,by omega⟩

lemma select_distinct (S : Site → Finset ℕ) (h : ∀ j, (S j).card = 7) :
    ∃ P : Site → ℕ, Function.Injective P ∧ ∀ j, P j ∈ S j := by
  suffices a : ∀ T : Finset Site, ∃ P : Site → ℕ, Set.InjOn P T ∧ ∀ j ∈ T, P j ∈ S j by
    obtain ⟨P,d,e⟩ := a univ
    exact ⟨P,fun x y => d (mem_univ _) (mem_univ _),fun j => e j (mem_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert j T hj ih =>
    obtain ⟨P,i,w⟩ := ih
    have l := card_le_univ (insert j T)
    rw [card_insert_of_not_mem hj,Fintype.card_fin] at l
    have b : ¬ S j ⊆ T.image P := fun e =>
      (by have := (card_le_card e).trans card_image_le;rw [h] at this;omega)
    obtain ⟨p,d,g⟩ := not_subset.mp b
    let Q := Function.update P j p
    have q : Q j = p := Function.update_self .. 
    have u : ∀ k ∈ T, Q k = P k := fun k hk =>
      Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk)) _ _
    refine ⟨Q,?_,?_⟩
    · intro x hx y hy v
      rcases mem_insert.mp hx with rfl|a
      · rcases mem_insert.mp hy with rfl|b
        · rfl
        exact False.elim (g (mem_image.mpr ⟨y,b,(u y b).symm.trans (v.symm.trans q)⟩))
      rcases mem_insert.mp hy with rfl|b
      · exact False.elim (g (mem_image.mpr ⟨x,a,(u x a).symm.trans (v.trans q)⟩))
      exact i a b ((u x a).symm.trans (v.trans (u y b)))
    intro x hx
    rcases mem_insert.mp hx with rfl|a
    · rwa [q]
    rw [u x a]
    exact w x a

def Bounded {r : ℕ} (s : Params r) := ∀ j, s.P j ≤ 23040 * scale r j (s.m j)

theorem choose_params {r : ℕ} (b : 30 < r) (m : Site → ℕ) (a : ∀ j, 0 < m j) :
    ∃ s : Params r, s.m = m ∧ Bounded s := by
  have l (j : Site) : r ≤ 180 * scale r j (m j) := by
    have h : 0 < height r j (m j) := by
      have := a j
      unfold height
      split <;> positivity
    have q : r ≤ r*m j := Nat.le_mul_of_pos_right _ (a j)
    rw [scale,← mul_assoc]
    exact q.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  choose S h u using fun j => choices _ (lt_of_lt_of_le (show 0 < r by omega) (l j))
  obtain ⟨P,d,p⟩ := select_distinct S h
  have g := fun j => u j _ (p j)
  exact ⟨⟨m,P,a,fun j => (g j).1,d,b,fun j => (l j).trans_lt (g j).2.1,
    fun j => (g j).2.1⟩,rfl,fun j => (g j).2.2.trans_eq (by rw [← mul_assoc];rfl)⟩

end Heal.Split

/-! ## Schedule -/

namespace Heal.Split
open Finset

variable {r : ℕ}

def sides (r m : ℕ) : Site → ℕ := ![r,r,r,r,r,m,m]

structure Schedule (s : Params r) (m : ℕ) : Prop where
  lengths : s.m = sides r m
  ceilLower : r^5 ≤ m^6
  minimal : ∀ z < m, z^6 < r^5
  bounded : Bounded s

lemma schedule_exists (b : 30 < r) : ∃ (s : Params r) (m : ℕ), Schedule s m := by
  have h : ∃ m : ℕ, r^5 ≤ m^6 := ⟨r,Nat.pow_le_pow_right (by omega) (by decide)⟩
  let m := Nat.find h
  have u : r^5 ≤ m^6 := Nat.find_spec h
  have v : 0 < m := by
    have w : 0 < r^5 := by positivity
    by_contra! l
    rw [show m = 0 by omega] at u
    simp at u
    omega
  have g : ∀ j, 0 < sides r m j := by
    intro j
    have cases7 : ∀ j : Site, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by decide
    rcases cases7 j with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact v | exact (show 0 < r by omega)
  obtain ⟨s,w,q⟩ := choose_params b _ g
  exact ⟨s,m,w,u,fun k e => lt_of_not_ge (Nat.find_min h e),q⟩

lemma Schedule.le {s : Params r} {m : ℕ} (a : Schedule s m) : m ≤ r := by
  by_contra! g
  exact not_le.mpr (a.minimal _ g) (Nat.pow_le_pow_right (by have := s.large;omega) (by decide))

lemma Schedule.upper {s : Params r} {m : ℕ} (a : Schedule s m) : m^6 ≤ 64 * r^5 := by
  have v := s.large
  by_cases h : m ≤ 1
  · have := Nat.pow_le_pow_left h 6
    have w : 0 < r^5 := by positivity
    exact this.trans (by rw [one_pow];omega)
  have u := a.minimal (m-1) (by omega)
  calc
    _ ≤ (2*(m-1))^6 := Nat.pow_le_pow_left (by omega) _
    _ = 64 * (m-1)^6 := by rw [mul_pow];rfl
    _ ≤ _ := Nat.mul_le_mul_left _ u.le

variable [hp : Fact r.Prime]

lemma pick_nonCube (h : r%3=1) :
    ∃ k : ZMod r, k ≠ 0 ∧ k^(r/3) ≠ 1 ∧ ∀ x : ZMod r, x^3 ≠ k := by
  have p := hp.out.two_le
  have u : ¬ ∀ a : (ZMod r)ˣ, a^(r/3) = 1 := by
    rw [FiniteField.forall_pow_eq_one_iff,ZMod.card]
    intro d
    have := Nat.le_of_dvd (by omega : 0 < r/3) d
    omega
  obtain ⟨a,d⟩ := not_forall.mp u
  have e : (a:ZMod r)^(r/3) ≠ 1 := by
    intro t
    apply d
    exact Units.ext (by rw [Units.val_pow_eq_pow_val,Units.val_one,t])
  refine ⟨a,a.ne_zero,e,fun x hx => ?_⟩
  have n : x ≠ 0 := by
    intro t
    rw [t,zero_pow (by decide : 3 ≠ 0)] at hx
    exact a.ne_zero hx.symm
  apply e
  rw [← hx,← pow_mul,show 3*(r/3) = r-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one n


def mixed (μ : ZMod r) (n : ∀ x, x^3 ≠ μ)
    (A : Site → Aff (ZMod r)) (G : Site → Row (Col (ZMod r))) (d : ∀ j, det (G j)=1) :
    Code r where
  μ := μ
  noncube := n
  T j := if flat j then (A j).motion else sl3 (G j) (d j)
  fixed j h x := by rw [if_pos h];rfl

theorem code_exists (e : r%3=1) : Nonempty (Code r) := by
  obtain ⟨μ,_,_,n⟩ := pick_nonCube e
  exact ⟨μ,n,fun _ => (Aff.identity (ZMod r)).motion,fun _ _ _ => rfl⟩

lemma large_prime (n : ℕ) : ∃ r, Nat.Prime r ∧ n < r ∧ r%3 = 1 := by
  let m := 3 * n.factorial
  have hm : 0 < m := Nat.mul_pos (by decide) n.factorial_pos
  let r := (m^2+m+1).minFac
  have hp : r.Prime := Nat.minFac_prime (by omega)
  letI : Fact r.Prime := ⟨hp⟩
  have a : (m:ZMod r)^2 + m + 1 = 0 := by
    have k : r ∣ m^2+m+1 := Nat.minFac_dvd _
    simpa using (CharP.cast_eq_zero_iff (ZMod r) r _).mpr k
  have b : ¬ r ∣ m := by
    intro v
    rw [(CharP.cast_eq_zero_iff (ZMod r) r _).mpr v] at a
    simp at a
  refine ⟨r,hp,lt_of_not_ge (fun g => b (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos g) _)),?_⟩
  have t : (m:ZMod r) ≠ 1 := by
    intro x
    rw [x] at a
    have h : ((3:ℕ):ZMod r) = 0 := by linear_combination a
    exact b (dvd_mul_of_dvd_left ((CharP.cast_eq_zero_iff (ZMod r) r _).mp h) _)
  have c : (m:ZMod r)^3 = 1 := by linear_combination ((m:ZMod r)-1)*a
  have e : (m:ZMod r)^(r%3) = m := by
    calc
      _ = (m:ZMod r)^(r%3) * ((m:ZMod r)^3)^(r/3) := by rw [c,one_pow,mul_one]
      _ = (m:ZMod r)^r := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ = _ := ZMod.pow_card _
  rcases (show r%3 = 0 ∨ r%3 = 1 ∨ r%3 = 2 by omega) with h|h|h
  · rw [h,pow_zero] at e
    exact (t e.symm).elim
  · exact h
  rw [h] at e
  apply False.elim
  apply t
  linear_combination c - ((m:ZMod r)+1)*e

end Heal.Split

/-! ## Rank -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section

def Equal3 {α : Type} (w : Row α) := w 0 = w 1 ∧ w 0 = w 2
def OneRank {p : ℕ} (X : Row (Col (ZMod p))) :=
  parallel (X 0) (X 1) ∧ parallel (X 0) (X 2)
def rankWeight (p : ℕ) (X : Row (Col ℤ)) :=
  if OneRank (fun i => cast p (X i)) then p else 1

namespace Params
variable {r : ℕ} [hr : Fact r.Prime]
variable (s : Params r) (t : Code r)
def D₂ (X : Row (Col ℤ)) :=
  rankWeight r X * ∏ j, rankWeight (s.P j) X

def admitted (p : Row (Point (ZMod r))) (w : s.Noise) :=
  ∀ i, s.Admissible t (p i) (fun j => w j i)

def fee (p : Row (Point (ZMod r))) (j : Site) (w : Row (s.Digit j)) :=
  if Equal3 (fun i => coord j (p i)) ∧ Equal3 w then s.P j else 1

def charge (p : Row (Point (ZMod r))) (w : s.Noise) :=
  if s.admitted t p w then s.D₂ (s.matrix t p w) else 0

variable {s t} {p : Row (Point (ZMod r))} {S : Finset (ZMod r)}
    {w : s.Noise} {X : Row (Col ℤ)}

lemma Realizes.rank_r (f : s.Realizes t p w X) (a : Alphabet S) (u : ∀ i, Grid S (p i)) :
    rankWeight r X = if Equal3 (xs p) then r else 1 := by
  have k (i : Fin 3) : parallel (cast r (X 0)) (cast r (X i)) ↔ xs p 0 = xs p i := by
    rw [(f 0).1,(f i).1]
    refine ⟨special_parallel s.thirty a (u 0).1 (u i).1,fun e => ?_⟩
    change (p 0).1 = (p i).1 at e
    rw [e]
    exact parallel_self _
  have h : OneRank (fun i => cast r (X i)) ↔ Equal3 (xs p) := and_congr (k _) (k _)
  by_cases g : Equal3 (xs p) <;> simp [rankWeight,h,g]

lemma Realizes.rank_p (f : s.Realizes t p w X) (a : Alphabet S) (u : ∀ i, Grid S (p i))
    (b : s.admitted t p w) (j : Site) :
    rankWeight (s.P j) X = s.fee p j (w j) := by
  have k (i : Fin 3) : parallel (cast (s.P j) (X 0)) (cast (s.P j) (X i)) ↔
      coord j (p 0) = coord j (p i) ∧ w j 0 = w j i := by
    rw [(f 0).2 j,(f i).2 j]
    exact admissible_pair a ((u _).atSite _) ((u _).atSite _) (b 0 j) (b i j)
  simp only [rankWeight,OneRank,fee,Equal3,k,and_assoc,and_left_comm,and_comm]

lemma charge_le (a : Alphabet S) (u : ∀ i, Grid S (p i)) (t : Code r) (w : s.Noise) :
    s.charge t p w ≤ (if Equal3 (xs p) then r else 1) * ∏ j, s.fee p j (w j) := by
  unfold charge
  split
  · rename_i b
    have f := s.realizes t p w
    unfold D₂
    rw [f.rank_r a u]
    exact Nat.mul_le_mul_left _ (le_of_eq (prod_congr rfl fun j _ => f.rank_p a u b j))
  exact Nat.zero_le _

end Params
end
end Heal.Split

/-! ## Fee -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section

lemma constant_card {α : Type} [Fintype α] :
    (univ.filter (fun w : Row α => Equal3 w)).card ≤ Fintype.card α := by
  let T := univ.filter (fun w : Row α => Equal3 w)
  have c (w : Row α) (h : w ∈ T) (i : Fin 3) : w i = w 0 := by
    obtain ⟨a,b⟩ := (mem_filter.mp h).2
    rcases cases3 i with rfl|rfl|rfl
    · rfl
    · exact a.symm
    exact b.symm
  have u : Set.InjOn (fun w : Row α => w 0) T :=
    fun w a v b e => funext fun i => (c w a i).trans (e.trans (c v b i).symm)
  exact (card_image_of_injOn u).symm.le.trans (card_le_univ _)

lemma row_card {α : Type} [Fintype α] : Fintype.card (Row α) = (Fintype.card α)^3 := by
  simp [Row,Fintype.card_fun]

namespace Params
variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)
def size (j : Site) := slots j (s.m j) * (s.m j)^2
omit hr in
lemma card_digit (j : Site) : Fintype.card (s.Digit j) = s.size j := by
  simp [Digit,size,pow_two]

def price (p : Row (Point (ZMod r))) (j : Site) := ∑ w, s.fee p j w

omit hr in
lemma price_le (p : Row (Point (ZMod r))) (j : Site) :
    s.price p j ≤ s.size j ^3 + s.size j * s.P j := by
  have v (w : Row (s.Digit j)) :
      s.fee p j w ≤ 1 + (if Equal3 w then s.P j else 0) := by
    unfold fee
    by_cases e : Equal3 w <;> simp [e]
    split <;> omega
  apply (sum_le_sum (s:=univ) (fun w _ => v w)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,row_card,
    smul_eq_mul,smul_eq_mul,mul_one,card_digit]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((constant_card (α:=s.Digit j)).trans_eq
    (s.card_digit j))) _

omit hr in
lemma price_exact {p : Row (Point (ZMod r))} {j : Site}
    (h : ¬Equal3 (fun i => coord j (p i))) : s.price p j = s.size j ^3 := by
  simp [price,fee,h,row_card,s.card_digit]

lemma fee_sum {S : Finset (ZMod r)} {p : Row (Point (ZMod r))} (a : Alphabet S)
    (u : ∀ i, Grid S (p i)) (t : Code r) :
    ∑ w, s.charge t p w ≤ (if Equal3 (xs p) then r else 1) * ∏ j, s.price p j := by
  unfold price
  rw [Fintype.prod_sum,mul_sum]
  exact sum_le_sum fun w _ => charge_le a u t w

end Params
end
end Heal.Split

/-! ## Cost -/

namespace Heal.Split
namespace Params
open Finset
open scoped Classical
variable {r m : ℕ} {s : Params r} [hr : Fact r.Prime]
variable (h : Schedule s m)

include h in
omit hr in
lemma first_scale (j : Site) (u : j.val < 5) : scale r j (s.m j) = s.size j ^2 := by
  have g : ∀ j : Site, j.val < 5 → j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
  unfold size
  rw [h.lengths]
  rcases g j u with rfl|rfl|rfl|rfl|rfl <;>
    first | (change 1*(r*r)^2 = (1*r^2)^2; ring) | (change (r*r)*(r*r)^2 = (r*r^2)^2; ring)

include h in
omit hr in
lemma first_price (p : Row (Point (ZMod r))) (j : Site) (u : j.val < 5) :
    s.price p j ≤ 23041 * s.size j ^3 := by
  have t := h.bounded j
  rw [first_scale h j u] at t
  exact (s.price_le p j).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ t) _).trans_eq (by ring))

include h in
omit hr in
lemma late_price (p : Row (Point (ZMod r))) (j : Site) (u : j=5 ∨ j=6) :
    s.price p j ≤ 23041 * (m^3 * (r*m)^3) := by
  have t := h.bounded j
  have g := s.price_le p j
  have b : scale r j (s.m j) = (r*m)^3 ∧ s.size j = m^3 := by
    unfold size
    rw [h.lengths]
    rcases u with rfl|rfl <;> change (r*m)*(r*m)^2 = _ ∧ m*m^2 = _ <;> constructor <;> ring
  rw [b.1] at t
  rw [b.2] at g
  have k : (m^3)^2 ≤ (r*m)^3 := by
    rw [← pow_mul,show 3*2=2*3 from rfl,pow_mul]
    exact Nat.pow_le_pow_left (by rw [pow_two];exact Nat.mul_le_mul_right _ h.le) _
  apply g.trans
  rw [pow_succ']
  exact (add_le_add (Nat.mul_le_mul_left _ k) (Nat.mul_le_mul_left _ t)).trans_eq (by ring)

include h in
omit hr in
lemma last_two (p : Row (Point (ZMod r))) :
    s.price p 5 * s.price p 6 ≤ 23041^2 * (if Equal3 (ys p) then r else 1) *
      (s.size 5 ^3 * s.size 6 ^3) := by
  by_cases e : Equal3 (ys p)
  · rw [if_pos e]
    apply (Nat.mul_le_mul (late_price h p 5 (.inl rfl)) (late_price h p 6 (.inr rfl))).trans
    unfold size
    rw [h.lengths]
    change _ ≤ 23041^2 * r * ((m*m^2)^3 * (m*m^2)^3)
    calc
      _ = (23041^2 * r * m^12) * r^5 := by ring
      _ ≤ (23041^2 * r * m^12) * m^6 := Nat.mul_le_mul_left _ h.ceilLower
      _ = _ := by ring
  rw [if_neg e,s.price_exact (p:=p) (j:=5) e,s.price_exact (p:=p) (j:=6) e]
  exact Nat.le_mul_of_pos_left _ (by decide)

end Params
end Heal.Split

/-! ## Bound -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section

lemma prod_seven (f : Site → ℕ) :
    (∏ j, f j) = f 0*(f 1*(f 2*(f 3*(f 4*(f 5*f 6))))) := by
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,prod_empty,mul_one]
  rfl

variable {r m : ℕ} {s : Params r}

def premium (r : ℕ) {α : Type} (x : Row α) := if Equal3 x then r else 1

lemma Params.price_prod (h : Schedule s m) (p : Row (Point (ZMod r))) :
    (∏ j, s.price p j) ≤ 23041^7 * premium r (ys p) * s.F^3 := by
  have b : s.F^3 = ∏ j, s.size j ^3 := by rw [prod_pow];rfl
  rw [prod_seven,b,prod_seven]
  apply (Nat.mul_le_mul (first_price h p 0 (by decide))
    (Nat.mul_le_mul (first_price h p 1 (by decide))
    (Nat.mul_le_mul (first_price h p 2 (by decide))
    (Nat.mul_le_mul (first_price h p 3 (by decide))
    (Nat.mul_le_mul (first_price h p 4 (by decide)) (last_two h p)))))).trans_eq
  unfold premium
  ring

variable [hr : Fact r.Prime]
def expense (x : Row (ZMod r)) := if vand x = 0 then premium r x else 0

def Params.mass (s : Params r) (t : Code r) (p : Row (Point (ZMod r))) :=
  ∑ w : s.Noise, if s.Window (s.matrix t p w) then s.charge t p w else 0

theorem Params.mass_le (h : Schedule s m) {S : Finset (ZMod r)} {p : Row (Point (ZMod r))}
    (a : Alphabet S) (u : ∀ i, Grid S (p i)) (t : Code r) :
    s.mass t p ≤ 23041^7 * s.F^3 * expense (xs p) * expense (ys p) := by
  have x : nz (xs p) := fun i => a.nz (u i).1
  have y : nz (ys p) := fun i => a.nz (u i).2
  have g (w : s.Noise) : s.Window (s.matrix t p w) ↔ vand (xs p)=0 ∧ vand (ys p)=0 :=
    (window_score (s.realizes t p w) x y).trans (score_zero t.noncube x y)
  by_cases b : vand (xs p)=0 ∧ vand (ys p)=0
  · simp only [mass,g,b,if_true,expense,b.1,b.2]
    apply (s.fee_sum a u t).trans
    exact (Nat.mul_le_mul_left _ (price_prod h p)).trans_eq (by unfold premium;ring)
  simp only [mass,g,if_neg b,sum_const_zero,Nat.zero_le]

end
end Heal.Split

/-! ## Sum -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ} [hr : Fact r.Prime] {S : Finset (ZMod r)}

def unpack (x : Row S) : Row (ZMod r) := fun i => x i

lemma repeat_card (S : Finset (ZMod r)) :
    (univ.filter (fun x : Row S => vand (unpack x)=0)).card ≤ 3*S.card^2 := by
  let P : Finset (S × S) := univ
  let a := P.image (fun x => ![x.1,x.1,x.2])
  let b := P.image (fun x => ![x.1,x.2,x.1])
  let c := P.image (fun x => ![x.1,x.2,x.2])
  have v : (univ.filter (fun x : Row S => vand (unpack x)=0)) ⊆ a ∪ b ∪ c := by
    intro x h
    have g := (mem_filter.mp h).2
    simp only [vand,unpack,mul_eq_zero,sub_eq_zero] at g
    rw [mem_union,mem_union]
    have e : ![x 0,x 1,x 2] = x := by
      funext i
      rcases cases3 i with rfl|rfl|rfl <;> rfl
    rcases g with (g|g)|g
    · have u : x 1=x 0 := Subtype.ext g
      exact .inl (.inl (mem_image.mpr ⟨(x 0,x 2),mem_univ _,by simpa only [u] using e⟩))
    · have u : x 2=x 0 := Subtype.ext g
      exact .inl (.inr (mem_image.mpr ⟨(x 0,x 1),mem_univ _,by simpa only [u] using e⟩))
    have u : x 2=x 1 := Subtype.ext g
    exact .inr (mem_image.mpr ⟨(x 0,x 1),mem_univ _,by simpa only [u] using e⟩)
  have ha : a.card ≤ P.card := card_image_le
  have hb : b.card ≤ P.card := card_image_le
  have hc : c.card ≤ P.card := card_image_le
  have d : P.card = S.card^2 := by simp [P,pow_two]
  have p := card_le_card v
  have u := card_union_le a b
  have w := card_union_le (a ∪ b) c
  omega

lemma expense_sum (S : Finset (ZMod r)) :
    ∑ x : Row S, expense (unpack x) ≤ 3*S.card^2 + S.card*r := by
  have h (x : Row S) : expense (unpack x) ≤
      (if vand (unpack x)=0 then 1 else 0) + (if Equal3 x then r else 0) := by
    have u : Equal3 (unpack x) ↔ Equal3 x := by simp [unpack,Equal3,Subtype.ext_iff]
    unfold expense premium
    by_cases g : Equal3 x <;> simp [u,g]
    split <;> omega
  apply (sum_le_sum (s:=univ) fun i _ => h i).trans
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one]
  exact add_le_add (repeat_card S) (Nat.mul_le_mul_right _ (constant_card.trans_eq (Fintype.card_coe _)))

lemma weighted_coordinate (b : 30 < r) (u : r-1 ≤ 90*S.card) :
    r * (∑ x : Row S, expense (unpack x)) ≤ 8554 * S.card^3 := by
  have q : r ≤ 91*S.card := by omega
  calc
    _ ≤ 91*S.card * (3*S.card^2 + S.card*(91*S.card)) :=
      Nat.mul_le_mul q ((expense_sum S).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ q) _))
    _ = _ := by ring

end
end Heal.Split

/-! ## Estimate -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section

variable {r m : ℕ} [hr : Fact r.Prime] {s : Params r} {S : Finset (ZMod r)}
def labels (x y : Row S) := fun i => ((x i).val,(y i).val)
def total (s : Params r) (S : Finset (ZMod r)) (t : Code r) :=
  ∑ x : Row S, ∑ y : Row S, s.mass t (labels x y)

/-- The unnormalized version of (10), with the full sample count explicit. -/
theorem equation10 (h : Schedule s m) (a : Alphabet S) (u : r-1 ≤ 90*S.card) (t : Code r) :
    r^2 * total s S t ≤ (23041^7 * 8554^2) * (S.card^2 * s.F)^3 := by
  let E := ∑ x : Row S, expense (unpack x)
  have g : total s S t ≤ 23041^7 * s.F^3 * E * E := by
    unfold total
    apply (sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
      Params.mass_le (p:=labels x y) h a (fun i => ⟨(x i).property,(y i).property⟩) t).trans_eq
    simp only [show ∀ x y : Row S, xs (labels x y) = unpack x from fun _ _ => rfl,
      show ∀ x y : Row S, ys (labels x y) = unpack y from fun _ _ => rfl,← mul_sum,← sum_mul]
    rfl
  have b : r*E ≤ 8554*S.card^3 := weighted_coordinate s.large u
  apply (Nat.mul_le_mul_left (r^2) g).trans
  calc
    _ = 23041^7 * s.F^3 * (r*E)^2 := by ring
    _ ≤ 23041^7 * s.F^3 * (8554*S.card^3)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
    _ = _ := by ring

theorem construction (b : 30 < r) (u : r%3=1) :
    ∃ (s : Params r) (m : ℕ) (S : Finset (ZMod r)), Schedule s m ∧ Alphabet S ∧
      r-1 ≤ 90*S.card ∧ Nonempty (Code r) ∧ ∀ t : Code r,
      Function.Injective (s.encode t S) ∧
      (∀ (p : Row (Point (ZMod r))), (∀ i, Grid S (p i)) → ∀ w : s.Noise,
        s.Window (s.matrix t p w) ↔ vand (xs p)=0 ∧ vand (ys p)=0) ∧
      r^2 * total s S t ≤ (23041^7 * 8554^2) * (S.card^2 * s.F)^3 := by
  obtain ⟨s,m,h⟩ := schedule_exists b
  obtain ⟨S,a,g⟩ := alphabet_exists r
  refine ⟨s,m,S,h,a,g,code_exists u,fun t => ⟨s.injective t S a,?_,equation10 h a g t⟩⟩
  intro p v w
  have x : nz (xs p) := fun i => a.nz (v i).1
  have y : nz (ys p) := fun i => a.nz (v i).2
  exact (Params.window_score (s.realizes t p w) x y).trans (score_zero t.noncube x y)

end
end Heal.Split

/-! ## Square -/

namespace Heal.Split
open Finset
open scoped Classical

variable {R : Type} [CommRing R]

def mult (G : Row (Col R)) (x : Col R) : Col R :=
  ⟨(G 0).a*x.a + (G 1).a*x.u + (G 2).a*x.v,
   (G 0).u*x.a + (G 1).u*x.u + (G 2).u*x.v,
   (G 0).v*x.a + (G 1).v*x.u + (G 2).v*x.v⟩

lemma alt_mult (a b c : Row R) (A B C : Col R) :
    alt (A.a • a+B.a • b+C.a • c) (A.u • a+B.u • b+C.u • c) (A.v • a+B.v • b+C.v • c) =
      det ![A,B,C] * alt a b c := by
  simp only [add1,add2,add3,smul1,smul2,smul3,eq12,eq13,eq23,mul_zero,zero_add,add_zero]
  rw [swap23 a b c,swap12 a b c,swap13 a b c,cyc1 a b c,cyc2 a b c]
  change _ = (A.a*(B.u*C.v-C.u*B.v) + B.a*(C.u*A.v-A.u*C.v) +
    C.a*(A.u*B.v-B.u*A.v))*alt a b c
  ring

lemma det_mult (G X : Row (Col R)) :
    det (fun i => mult G (X i)) = det G * det X :=
  alt_mult (fun i => (X i).a) (fun i => (X i).u) (fun i => (X i).v) (G 0) (G 1) (G 2)


lemma shift_cast (r : ℕ) (G : Row (Col ℤ)) (x : Col ℤ) :
    cast r (mult G x) = mult (fun i => cast r (G i)) (cast r x) := by
  simp [cast,mult]

lemma equal_square {r : ℕ} (Y : Row (Col ℤ)) (e : Equal3 (fun i => cast r (Y i))) :
    (r:ℤ)^2 ∣ det Y := by
  simp only [Equal3,cast,Col.mk.injEq,ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  obtain ⟨⟨⟨a,f⟩,⟨b,g⟩,⟨c,h⟩⟩,⟨d,j⟩,⟨k,l⟩,⟨m,n⟩⟩ := e
  refine ⟨det ![Y 0,⟨a,b,c⟩,⟨d,k,m⟩],?_⟩
  change _ = (r:ℤ)^2 * ((Y 0).a*(b*m-k*c)+a*(k*(Y 0).v-(Y 0).u*m)+d*((Y 0).u*c-b*(Y 0).v))
  rw [det,alt]
  rw [sub_eq_iff_eq_add.mp f,sub_eq_iff_eq_add.mp g,sub_eq_iff_eq_add.mp h,
    sub_eq_iff_eq_add.mp j,sub_eq_iff_eq_add.mp l,sub_eq_iff_eq_add.mp n]
  ring

namespace Params
variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)

def Orbit (X Y : Row (Col ℤ)) :=
  ∃ G : Row (Col ℤ), ((det G:ℤ):ZMod s.h) = 1 ∧
    ∀ i, cast s.h (Y i) = cast s.h (mult G (X i))

omit hr in
lemma Orbit.determinant {X Y : Row (Col ℤ)} (a : s.Orbit X Y) :
    (s.h:ℤ) ∣ det X - det Y := by
  obtain ⟨G,g,c⟩ := a
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,det_cast]
  simp only [c]
  rw [← det_cast,det_mult,Int.cast_mul,g,one_mul]

omit hr in
lemma Orbit.square {X Y : Row (Col ℤ)} (a : s.Orbit X Y)
    (e : Equal3 (fun i => cast r (X i))) : (r:ℤ)^2 ∣ det Y := by
  obtain ⟨G,_,c⟩ := a
  have v (i : Fin 3) := descend (show r ∣ s.h from dvd_mul_right ..) (c i)
  apply equal_square
  simp only [Equal3,v,shift_cast]
  exact ⟨congrArg _ e.1,congrArg _ e.2⟩

def extra (t : Code r) (p : Row (Point (ZMod r))) (w : s.Noise) :=
  Equal3 (xs p) → (r:ℤ)^2 ∣ s.signed (s.J t p w)

def refined (t : Code r) (p : Row (Point (ZMod r))) (w : s.Noise) :=
  vand (xs p)=0 ∧ vand (ys p)=0 ∧ s.extra t p w

variable {s} {t : Code r} {p : Row (Point (ZMod r))} {w : s.Noise} {X Y : Row (Col ℤ)}

theorem actual (f : s.Realizes t p w X) (a : s.Orbit X Y) (b : 2*|det Y| ≤ (s.L:ℤ)) :
    det Y = s.signed (s.J t p w) := by
  obtain ⟨_,v⟩ := s.hdvd.mp (Orbit.determinant s a)
  exact s.unique_signed (s.J_size t p w) b
    (fun j => ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr (v j)).trans (f.pdet j))

theorem necessary (f : s.Realizes t p w X) (a : s.Orbit X Y) (b : 2*|det Y| ≤ (s.L:ℤ))
    (u : nz (xs p)) (v : nz (ys p)) : s.refined t p w := by
  have e := (score_zero t.noncube u v).mp ((window_score f u v).mp ⟨det Y,b,Orbit.determinant s a⟩)
  refine ⟨e.1,e.2,fun c => ?_⟩
  rw [← actual f a b]
  apply Orbit.square s a
  simp only [Equal3,fun i => (f i).1]
  exact ⟨congrArg special c.1,congrArg special c.2⟩

end Params
end Heal.Split

/-! ## Edit -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section
structure Edit (α β : Type) where
  get : α → β
  put : α → β → α
  erase : ∀ x d, get (put x d) = d
  restore : ∀ x, put x (get x) = x
  replace : ∀ x d e, put (put x d) e = put x e

namespace Edit
variable {α β γ : Type}

def comp (p : Edit α β) (q : Edit β γ) : Edit α γ where
  get x := q.get (p.get x)
  put x d := p.put x (q.put (p.get x) d)
  erase x d := by rw [p.erase,q.erase]
  restore x := by rw [q.restore,p.restore]
  replace x d e := by rw [p.erase,p.replace,q.replace]

def pi {ι : Type} [DecidableEq ι] (A : ι → Type) (j : ι) : Edit (∀ i, A i) (A j) where
  get x := x j
  put x d := Function.update x j d
  erase _ _ := Function.update_self ..
  restore _ := Function.update_eq_self ..
  replace _ _ _ := Function.update_idem ..

def fst (α β : Type) : Edit (α × β) α where
  get x := x.1
  put x d := (d,x.2)
  erase _ _ := rfl
  restore _ := rfl
  replace _ _ _ := rfl

def snd (α β : Type) : Edit (α × β) β where
  get x := x.2
  put x d := (x.1,d)
  erase _ _ := rfl
  restore _ := rfl
  replace _ _ _ := rfl

theorem saving [Fintype α] [Fintype β] (e : Edit α β) (G : α → Prop) (W : α → ℕ)
    (free : ∀ x d, W (e.put x d) = W x)
    (unique : ∀ x d, G x → G (e.put x d) → d = e.get x) :
    Fintype.card β * (∑ x, if G x then W x else 0) ≤ ∑ x, W x := by
  let T := (univ.filter G) ×ˢ (univ : Finset β)
  let f := fun a : α × β => e.put a.1 a.2
  have b : Set.InjOn f T := by
    rintro ⟨x,d⟩ a ⟨y,j⟩ c q
    have t : e.put x d = e.put y j := q
    have k : e.put x (e.get y) = y := by rw [← e.replace x d,t,e.replace,e.restore]
    have v := unique x (e.get y) (mem_filter.mp (mem_product.mp a).1).2
      (k.symm ▸ (show G y from (mem_filter.mp (mem_product.mp c).1).2))
    rw [v,e.restore] at k
    exact Prod.ext k ((e.erase x d).symm.trans ((congrArg e.get t).trans (e.erase y j)))
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (T.image f)) (f:=W))
  rw [sum_image b]
  unfold T f
  rw [sum_product]
  simp only [free,sum_const,card_univ,smul_eq_mul,← mul_sum,← sum_filter,le_refl]

end Edit
end
end Heal.Split

/-! ## Slope -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section

def pick (k : Bool) : Fin 3 := if k then 1 else 2
def slope {R : Type} [CommRing R] (k b : Bool) (X : Row (Col R)) :=
  let x := X 0
  let y := X (pick (!k))
  let c := if b then x.a*y.v-y.a*x.v else y.a*x.u-x.a*y.u
  if k then c else -c

lemma slope_cast (r : ℕ) (k b : Bool) (X : Row (Col ℤ)) :
    ((slope k b X : ℤ) : ZMod r) = slope k b (fun i => cast r (X i)) := by
  cases k <;> cases b <;> simp [cast,slope]

def changeEntry (b : Bool) (x : Col ℤ) (v : ℤ) : Col ℤ :=
  if b then ⟨x.a,x.u+v,x.v⟩ else ⟨x.a,x.u,x.v+v⟩

lemma slope_formula (k b : Bool) (X : Row (Col ℤ)) (v : ℤ) :
    det (Function.update X (pick k) (changeEntry b (X (pick k)) v)) - det X =
      v * slope k b X := by
  cases k <;> cases b <;> simp [pick,slope,det,alt,Function.update,changeEntry] <;> ring

namespace Params
variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r)
def residue (p : Row (Point (ZMod r))) := fun i => s.localF t 3 (coord 3 (p i))

theorem direction {S : Finset (ZMod r)} {p : Row (Point (ZMod r))}
    (a : Alphabet S) (u : ∀ i, Grid S (p i)) (e : ¬ Equal3 (ys p)) :
    ∃ k b, slope k b (s.residue t p) ≠ 0 := by
  by_contra! q
  have h (i : Fin 3) (g : dep (s.residue t p 0) (s.residue t p i)) : ys p 0 = ys p i := by
    have l (j : Fin 3) : (s.residue t p j).a = 1 := by
      rw [residue,localF,t.fixed 3 (by decide)]
      rfl
    obtain ⟨x,y⟩ := g
    rw [l,l,one_mul,one_mul,sub_eq_zero] at x y
    have b : parallel (s.residue t p 0) (s.residue t p i) := by
      simp [parallel,dep,l,x,y]
    exact ratio_sep a s.thirty (idx 3) (u 0).2 (u i).2 ((t.T 3).minor b)
  apply e
  constructor
  · apply h 1
    constructor
    · have c := q false false
      simpa [slope,pick,sub_eq_zero,eq_comm] using c
    have c := q false true
    simp [slope,pick] at c
    linear_combination -c
  apply h 2
  constructor
  · have c := q true false
    simp [slope,pick] at c
    linear_combination -c
  simpa [slope,pick] using q true true

end Params
end
end Heal.Split

/-! ## Change -/

namespace Heal.Split.Params
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)
abbrev Axis := Fin (s.m 3)
def selector (b : Bool) : Edit (s.Digit 3) s.Axis :=
  (Edit.snd _ _).comp (if b then Edit.fst _ _ else Edit.snd _ _)
def axis (k b : Bool) : Edit s.Noise s.Axis :=
  (Edit.pi (fun i => Row (s.Digit i)) 3).comp
    ((Edit.pi (fun _ : Fin 3 => s.Digit 3) (pick k)).comp (s.selector b))

omit hr in
lemma other (k b : Bool) (w : s.Noise) (d : s.Axis) (j : Site) (e : j ≠ 3) :
    (s.axis k b).put w d j = w j := Function.update_of_ne e _ _

omit hr in
lemma here (k b : Bool) (w : s.Noise) (d : s.Axis) :
    (s.axis k b).put w d 3 = Function.update (w 3) (pick k) ((s.selector b).put (w 3 (pick k)) d) :=
  by simp [axis,Edit.comp,Edit.pi]

variable (t : Code r)
lemma change_raw (b : Bool) (z : ZMod r) (v : s.Digit 3) (d : s.Axis) :
    s.raw t 3 z ((s.selector b).put v d) =
      changeEntry b (s.raw t 3 z v) (r*((d.val:ℤ)-((s.selector b).get v).val)) := by
  cases b <;>
    simp [selector,Edit.snd,Edit.comp,Edit.fst,changeEntry,raw,lift] <;> ring

def block (p : Row (Point (ZMod r))) (w : s.Noise) :=
  fun i => s.raw t 3 (coord 3 (p i)) (w 3 i)

lemma change_J (p : Row (Point (ZMod r))) (w : s.Noise) (k b : Bool) (d : s.Axis) :
    s.J t p ((s.axis k b).put w d) 3 - s.J t p w 3 =
    (r*((d.val:ℤ)-((s.axis k b).get w).val))*slope k b (s.block t p w) := by
  rw [← slope_formula]
  unfold J
  rw [s.here]
  congr 2
  funext i
  by_cases g : i = pick k
  · subst i
    rw [Function.update_self,Function.update_self,s.change_raw]
    rfl
  rw [Function.update_of_ne g,Function.update_of_ne g]
  rfl

lemma change_sum (p : Row (Point (ZMod r))) (w : s.Noise) (k b : Bool) (d : s.Axis) :
    s.signed (s.J t p ((s.axis k b).put w d)) - s.signed (s.J t p w) =
    (r:ℤ) * (s.co 3 * slope k b (s.block t p w) * ((d.val:ℤ)-((s.axis k b).get w).val)) := by
  unfold signed
  rw [← sum_sub_distrib,sum_eq_single 3]
  · rw [← mul_sub,s.change_J]
    ring
  · intro j _ g
    unfold J
    rw [s.other k b w d j g,sub_self]
  simp

end
end Heal.Split.Params

/-! ## Gain -/

namespace Heal.Split.Params
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r)
    {S : Finset (ZMod r)} {p : Row (Point (ZMod r))}

lemma force_digit (m : s.m 3 ≤ r) (x : Equal3 (xs p))
    (k b : Bool) (u : slope k b (s.residue t p) ≠ 0) (w : s.Noise) (d : s.Axis)
    (g : s.extra t p w) (h : s.extra t p ((s.axis k b).put w d)) :
    d = (s.axis k b).get w := by
  have v := dvd_sub (h x) (g x)
  rw [s.change_sum,pow_two] at v
  have nr : (r:ℤ) ≠ 0 := by exact_mod_cast hr.out.ne_zero
  have z := (mul_dvd_mul_iff_left nr).mp v
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_mul,
    Int.cast_natCast,slope_cast,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at z
  have e : slope k b (fun i => cast r (s.block t p w i)) ≠ 0 := by
    simp only [block,raw_cast]
    exact u
  have q := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero (s.away 3) e))
  apply Fin.ext
  have a := congrArg ZMod.val q
  rw [ZMod.val_natCast_of_lt (d.isLt.trans_le m),
    ZMod.val_natCast_of_lt (((s.axis k b).get w).isLt.trans_le m)] at a
  exact a

def reduced (p : Row (Point (ZMod r))) :=
  ∑ w : s.Noise, if s.extra t p w then s.charge t p w else 0

def budget (p : Row (Point (ZMod r))) (w : s.Noise) :=
  premium r (xs p) * ∏ j, s.fee p j (w j)

omit hr in
lemma budget_free (y : ¬ Equal3 (ys p)) (k b : Bool) (w : s.Noise) (d : s.Axis) :
    s.budget p ((s.axis k b).put w d) = s.budget p w := by
  unfold budget
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases h : j=3
  · subst j
    have u : ¬ Equal3 (fun i => coord 3 (p i)) := y
    simp [fee,u]
  rw [s.other k b w d j h]

omit hr in
lemma budget_sum (p : Row (Point (ZMod r))) :
    ∑ w, s.budget p w = premium r (xs p) * ∏ j, s.price p j := by
  unfold price budget
  rw [Fintype.prod_sum,mul_sum]

lemma reduced_le (a : Alphabet S) (v : ∀ i, Grid S (p i)) :
    s.reduced t p ≤ premium r (xs p) * ∏ j, s.price p j := by
  apply le_trans _ (s.fee_sum a v t)
  apply sum_le_sum
  intro w _
  split <;> simp

theorem gain (a : Alphabet S) (v : ∀ i, Grid S (p i)) (m : s.m 3 ≤ r)
    (x : Equal3 (xs p)) (y : ¬ Equal3 (ys p)) :
    s.m 3 * s.reduced t p ≤ premium r (xs p) * ∏ j, s.price p j := by
  obtain ⟨k,b,u⟩ := s.direction t a v y
  have g := (s.axis k b).saving (s.extra t p) (s.budget p) (s.budget_free y k b)
    (s.force_digit t m x k b u)
  rw [s.budget_sum,Fintype.card_fin] at g
  apply le_trans _ g
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro w _
  split
  · exact charge_le a v t w
  exact le_rfl

end
end Heal.Split.Params

/-! ## Width -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section
variable {r m : ℕ} {s : Params r}

structure Uniform (s : Params r) (m : ℕ) : Prop where
  same : ∀ j, s.m j = m
  le : m ≤ r
  enough : r^16 ≤ m^17
  bounded : Bounded s

def dim (j : Site) := if flat j then 2 else 3
def rate (r m : ℕ) {α : Type} (x : Row α) := if Equal3 x then r else m

namespace Uniform
variable (h : Uniform s m)

include h in
lemma pos : 0 < m := (s.pos 0).trans_eq (h.same 0)

include h in
lemma sizes (j : Site) : s.size j = m ^ dim j ∧ scale r j (s.m j) = (r*m)^dim j := by
  rw [Params.size,h.same]
  unfold dim scale height slots
  split <;> constructor <;> ring

include h in
lemma volume : s.F = m^17 := by
  change ∏ j, s.size j = _
  simp only [fun j => (h.sizes j).1]
  rw [prod_seven]
  change m^2*(m^2*(m^3*(m^2*(m^2*(m^3*m^3))))) = m^17
  ring

include h in
lemma grows (k : ℕ) (u : k ≤ 16) : r^k ≤ m^(k+1) := by
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le u
  apply le_of_mul_le_mul_right _ (show 0 < r^n by have := s.large;positivity)
  rw [← pow_add,← e]
  apply h.enough.trans
  rw [show 17=k+1+n by omega,pow_add m (k+1)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le n)

include h in
lemma site_rate (p : Row (Point (ZMod r))) (j : Site) :
    s.price p j ≤ 23041 * s.size j ^2 *
      rate r m (fun i => coord j (p i)) ^ dim j := by
  obtain ⟨g,f⟩ := h.sizes j
  by_cases u : Equal3 (fun i => coord j (p i))
  · rw [rate,if_pos u]
    have q := h.bounded j
    rw [f,mul_pow] at q
    apply (s.price_le p j).trans
    rw [g,pow_succ' (m^dim j) 2]
    have b : (m^dim j)^2 ≤ r^dim j * m^dim j := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le _)
    exact (add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ q)).trans_eq (by ring)
  rw [s.price_exact u,rate,if_neg u,← g]
  calc
    _ ≤ 23041 * s.size j ^3 := Nat.le_mul_of_pos_left _ (by decide)
    _ = _ := by ring

include h in
lemma prices (p : Row (Point (ZMod r))) :
    (∏ j, s.price p j) ≤ 23041^7 * s.F^2 * (rate r m (xs p)^7 * rate r m (ys p)^10) := by
  apply (prod_le_prod' (s:=univ) fun j _ => h.site_rate p j).trans_eq
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_const,card_univ,Fintype.card_fin]
  change 23041^7 * s.F^2 * _ = _
  congr 1
  rw [prod_seven]
  let a := rate r m (xs p)
  let b := rate r m (ys p)
  change a^2*(a^2*(a^3*(b^2*(b^2*(b^3*b^3))))) = a^7*b^10
  ring

end Uniform
end
end Heal.Split

/-! ## Strong -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section
variable {r m : ℕ} {s : Params r}

def saving (m : ℕ) {α : Type} (x y : Row α) :=
  if Equal3 x ∧ ¬ Equal3 y then m else 1

lemma Uniform.compensate (h : Uniform s m) {α : Type} (x y : Row α) :
    rate r m x ^7 * rate r m y ^10 ≤ saving m x y * (premium r y * s.F) := by
  rw [h.volume]
  unfold saving premium rate
  by_cases u : Equal3 x
  · by_cases v : Equal3 y
    · rw [if_pos u,if_pos v,if_neg (fun e => e.2 v),if_pos v,one_mul,
        ← pow_add,show 7+10=16+1 from rfl,pow_succ']
      exact Nat.mul_le_mul_left _ h.enough
    rw [if_pos u,if_neg v,if_pos ⟨u,v⟩,if_neg v,one_mul]
    exact (Nat.mul_le_mul_right (m^10) (h.grows 7 (by decide))).trans_eq (by ring)
  rw [if_neg u,if_neg (show ¬ (Equal3 x ∧ ¬ Equal3 y) from fun e => u e.1),one_mul]
  by_cases v : Equal3 y
  · rw [if_pos v,if_pos v,pow_succ' r 9]
    exact (Nat.mul_le_mul_left (m^7) (Nat.mul_le_mul_left r (h.grows 9 (by decide)))).trans_eq
      (by ring)
  rw [if_neg v,if_neg v,one_mul,← pow_add]

variable [hr : Fact r.Prime] {S : Finset (ZMod r)} {p : Row (Point (ZMod r))}

theorem Uniform.fixed (h : Uniform s m) (a : Alphabet S) (v : ∀ i, Grid S (p i)) (t : Code r) :
    s.reduced t p ≤ 23041^7 * s.F^3 * premium r (xs p) * premium r (ys p) := by
  let d := saving m (xs p) (ys p)
  have u : 0 < d := by unfold d saving;split;exact h.pos;decide
  have g : d * s.reduced t p ≤ premium r (xs p) * ∏ j, s.price p j := by
    unfold d saving
    split
    · rename_i e
      rw [← h.same 3]
      exact s.gain t a v ((h.same 3).trans_le h.le) e.1 e.2
    rw [one_mul]
    exact s.reduced_le t a v
  apply le_of_mul_le_mul_left _ u
  apply g.trans
  apply (Nat.mul_le_mul_left _ (h.prices p)).trans
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h.compensate (xs p) (ys p)))).trans_eq
    (by unfold d;ring)

def Params.refinedMass (s : Params r) (t : Code r) (p : Row (Point (ZMod r))) :=
  ∑ w : s.Noise, if s.refined t p w then s.charge t p w else 0

theorem Uniform.mass (h : Uniform s m) (a : Alphabet S) (v : ∀ i, Grid S (p i)) (t : Code r) :
    s.refinedMass t p ≤ 23041^7 * s.F^3 * expense (xs p) * expense (ys p) := by
  by_cases b : vand (xs p)=0 ∧ vand (ys p)=0
  · simp only [Params.refinedMass,Params.refined,b.1,b.2,true_and,expense,if_true]
    exact h.fixed a v t
  have q (w : s.Noise) : ¬ s.refined t p w := fun e => b ⟨e.1,e.2.1⟩
  simp [Params.refinedMass,q]

def refinedTotal (s : Params r) (S : Finset (ZMod r)) (t : Code r) :=
  ∑ x : Row S, ∑ y : Row S, s.refinedMass t (labels x y)

theorem uniform_rank (h : Uniform s m) (a : Alphabet S) (u : r-1 ≤ 90*S.card) (t : Code r) :
    r^2 * refinedTotal s S t ≤ (23041^7 * 8554^2) * (S.card^2 * s.F)^3 := by
  let E := ∑ x : Row S, expense (unpack x)
  have g : refinedTotal s S t ≤ 23041^7 * s.F^3 * E * E := by
    unfold refinedTotal
    apply (sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
      h.mass (p:=labels x y) a (fun i => ⟨(x i).property,(y i).property⟩) t).trans_eq
    simp only [show ∀ x y : Row S, xs (labels x y) = unpack x from fun _ _ => rfl,
      show ∀ x y : Row S, ys (labels x y) = unpack y from fun _ _ => rfl,← mul_sum,← sum_mul]
    rfl
  have b : r*E ≤ 8554*S.card^3 := weighted_coordinate s.large u
  apply (Nat.mul_le_mul_left (r^2) g).trans
  calc
    _ = 23041^7 * s.F^3 * (r*E)^2 := by ring
    _ ≤ 23041^7 * s.F^3 * (8554*S.card^3)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
    _ = _ := by ring


end
end Heal.Split

/-! ## Scales -/

namespace Heal.Split
open Finset
noncomputable section

def width (r : ℕ) := ⌈((r:ℝ)^16 * Real.log r) ^ ((17:ℝ)⁻¹)⌉₊

theorem width_bounds {r : ℕ} (e : 30 < r) :
    r^16 ≤ width r ^17 ∧ width r ≤ r ∧
      (r:ℝ)^16 * Real.log r ≤ (width r:ℝ)^17 ∧
      (width r:ℝ)^17 ≤ 2^17 * ((r:ℝ)^16 * Real.log r) := by
  have b : 30 < (r:ℝ) := by exact_mod_cast e
  have u : 1 ≤ Real.log r := by
    apply le_trans _ (Real.log_le_log (show (0:ℝ)<2*2 by norm_num) (by linarith : 2*2 ≤ (r:ℝ)))
    rw [Real.log_mul (by norm_num) (by norm_num)]
    have a := Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [Real.log_inv] at a
    linarith
  have v := Real.log_le_sub_one_of_pos (show 0 < (r:ℝ) by linarith)
  let x := ((r:ℝ)^16 * Real.log r) ^ ((17:ℝ)⁻¹)
  have y : 0 ≤ (r:ℝ)^16 * Real.log r := mul_nonneg (by positivity) (by linarith)
  have h : 0 ≤ x := Real.rpow_nonneg y _
  have p : x^17 = (r:ℝ)^16 * Real.log r := by
    simpa [x] using Real.rpow_inv_natCast_pow y (by decide : (17:ℕ) ≠ 0)
  have a : x ≤ (width r:ℝ) := Nat.le_ceil x
  have d : (r:ℝ)^16 ≤ x^17 := by
    rw [p]; exact le_mul_of_one_le_right (by positivity) u
  have f := pow_le_pow_left₀ h a 17
  have g : 1 ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (17:ℕ) ≠ 0) h
    rw [one_pow]
    exact (one_le_pow₀ (by linarith : (1:ℝ)≤r)).trans d
  refine ⟨?_,?_,p.symm.le.trans f,?_⟩
  · exact_mod_cast d.trans f
  · apply Nat.ceil_le.mpr
    apply le_of_pow_le_pow_left₀ (by decide : (17:ℕ) ≠ 0) (by positivity)
    change x^17 ≤ _
    rw [p,pow_succ (r:ℝ) 16]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q : (width r:ℝ) < x+1 := Nat.ceil_lt_add_one h
  rw [← p,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

variable {r m : ℕ} {s : Params r}
lemma uniform_exists {r m : ℕ} (b : 30 < r) (u : r^16 ≤ m^17) (v : m ≤ r) :
    ∃ s : Params r, Uniform s m := by
  have l : 0 < m := by
    have z : 0 < r^16 := by positivity
    by_contra! e
    rw [show m=0 by omega,zero_pow (by decide : 17 ≠ 0)] at u
    omega
  obtain ⟨s,g,q⟩ := choose_params b (fun _ => m) (fun _ => l)
  exact ⟨s,fun j => congrFun g j,v,u,q⟩

lemma Uniform.modulus (h : Uniform s m) :
    180^7 * r * (r*m)^17 ≤ s.h ∧ s.h ≤ 23040^7 * r * (r*m)^17 := by
  have e (c : ℕ) : r * (∏ j : Site, c * scale r j (s.m j)) = c^7 * r * (r*m)^17 := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    simp only [fun j => (h.sizes j).2]
    rw [prod_seven]
    let d := r*m
    change r*(c^7 * (d^2*(d^2*(d^3*(d^2*(d^2*(d^3*d^3))))))) = c^7*r*d^17
    ring
  rw [← e 180,← e 23040]
  exact ⟨Nat.mul_le_mul_left _ (prod_le_prod' fun j _ => (s.lower j).le),
    Nat.mul_le_mul_left _ (prod_le_prod' fun j _ => h.bounded j)⟩

end
end Heal.Split

/-! ## UniformMain -/

namespace Heal.Split
variable {r : ℕ} [hr : Fact r.Prime]

theorem uniform_construction (b : 30 < r) (c : r%3=1) :
    ∃ (s : Params r) (S : Finset (ZMod r)), Uniform s (width r) ∧ Alphabet S ∧
      r-1 ≤ 90*S.card ∧ s.F = width r ^17 ∧ Nonempty (Code r) ∧ ∀ t : Code r,
      Function.Injective (s.encode t S) ∧
      (∀ p : Row (Point (ZMod r)), (∀ i, Grid S (p i)) → ∀ (w : s.Noise) (Y : Row (Col ℤ)),
        s.Orbit (s.matrix t p w) Y → 2*|det Y| ≤ (s.L:ℤ) →
        det Y = s.signed (s.J t p w) ∧ s.refined t p w) ∧
      r^2 * refinedTotal s S t ≤ (23041^7 * 8554^2) * (S.card^2 * s.F)^3 := by
  obtain ⟨l,u,_⟩ := width_bounds b
  obtain ⟨s,h⟩ := uniform_exists b l u
  obtain ⟨S,a,g⟩ := alphabet_exists r
  refine ⟨s,S,h,a,g,h.volume,code_exists c,fun t => ⟨s.injective t S a,?_,uniform_rank h a g t⟩⟩
  intro p v w Y e d
  have x : nz (xs p) := fun i => a.nz (v i).1
  have y : nz (ys p) := fun i => a.nz (v i).2
  have f := s.realizes t p w
  exact ⟨Params.actual f e d,Params.necessary f e d x y⟩

end Heal.Split

/-! ## Boost -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section
variable {r m : ℕ} {s : Params r}

lemma Uniform.refund (h : Uniform s m) {α : Type} (x y : Row α)
    (q : Equal3 x ∨ Equal3 y) :
    rate r m x ^7 * rate r m y ^10 ≤ saving m x y * (premium r y * r^16) := by
  by_cases g : Equal3 y
  · have t : rate r m x ≤ r := by unfold rate;split;exact le_rfl;exact h.le
    have u : saving m x y = 1 := if_neg (fun e => e.2 g)
    rw [u,one_mul,show premium r y=r from if_pos g,show rate r m y=r from if_pos g]
    exact (Nat.mul_le_mul_right (r^10) (Nat.pow_le_pow_left t 7)).trans_eq (by ring)
  have v := q.resolve_right g
  rw [show saving m x y=m from if_pos ⟨v,g⟩,show premium r y=1 from if_neg g,
    show rate r m x=r from if_pos v,show rate r m y=m from if_neg g,pow_succ m 9]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right m (Nat.pow_le_pow_left h.le 9))).trans_eq (by ring)

variable [hr : Fact r.Prime] {S : Finset (ZMod r)} {p : Row (Point (ZMod r))}

def fixedCoord (p : Row (Point (ZMod r))) := Equal3 (xs p) ∨ Equal3 (ys p)

lemma Uniform.refund_fixed (h : Uniform s m) (a : Alphabet S)
    (v : ∀ i, Grid S (p i)) (t : Code r) (q : fixedCoord p) :
    s.F * s.reduced t p ≤ r^16 * (23041^7 * s.F^3 * premium r (xs p) * premium r (ys p)) := by
  let d := saving m (xs p) (ys p)
  have u : 0 < d := by unfold d saving;split;exact h.pos;decide
  have g : d * s.reduced t p ≤ premium r (xs p) * ∏ j, s.price p j := by
    unfold d saving
    split
    · rename_i e
      rw [← h.same 3]
      exact s.gain t a v ((h.same 3).trans_le h.le) e.1 e.2
    rw [one_mul]
    exact s.reduced_le t a v
  apply le_of_mul_le_mul_left _ u
  rw [mul_left_comm d s.F]
  apply (Nat.mul_le_mul_left s.F g).trans
  apply (Nat.mul_le_mul_left s.F (Nat.mul_le_mul_left _ (h.prices p))).trans
  exact (Nat.mul_le_mul_left s.F (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (h.refund (xs p) (ys p) q)))).trans_eq (by unfold d;ring)

def constantTotal (s : Params r) (S : Finset (ZMod r)) (t : Code r) :=
  ∑ x : Row S, ∑ y : Row S, if fixedCoord (labels x y) then s.refinedMass t (labels x y) else 0

theorem constant_rank (h : Uniform s m) (a : Alphabet S) (u : r-1 ≤ 90*S.card) (t : Code r) :
    s.F * (r^2 * constantTotal s S t) ≤ r^16 * ((23041^7 * 8554^2) * (S.card^2 * s.F)^3) := by
  have g (p : Row (Point (ZMod r))) (v : ∀ i, Grid S (p i)) :
      s.F * (if fixedCoord p then s.refinedMass t p else 0) ≤
        r^16 * (23041^7 * s.F^3 * expense (xs p) * expense (ys p)) := by
    by_cases b : vand (xs p)=0 ∧ vand (ys p)=0
    · simp only [Params.refinedMass,Params.refined,b.1,b.2,true_and,expense,if_true]
      split
      · exact h.refund_fixed a v t (by assumption)
      simp
    have k (w : s.Noise) : ¬ s.refined t p w := fun e => b ⟨e.1,e.2.1⟩
    simp [Params.refinedMass,k]
  let E := ∑ x : Row S, expense (unpack x)
  have b : r*E ≤ 8554*S.card^3 := weighted_coordinate s.large u
  have l : s.F * constantTotal s S t ≤ r^16 * (23041^7 * s.F^3 * E * E) := by
    unfold constantTotal
    simp only [mul_sum]
    apply (sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
      g (labels x y) (fun i => ⟨(x i).property,(y i).property⟩)).trans_eq
    simp only [show ∀ x y : Row S, xs (labels x y) = unpack x from fun _ _ => rfl,
      show ∀ x y : Row S, ys (labels x y) = unpack y from fun _ _ => rfl,← mul_sum,← sum_mul]
    rfl
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left (r^2) l).trans
  calc
    _ = r^16 * (23041^7 * s.F^3 * (r*E)^2) := by ring
    _ ≤ r^16 * (23041^7 * s.F^3 * (8554*S.card^3)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _))
    _ = _ := by ring

end
end Heal.Split

/-! ## Tail -/

namespace Heal.Split
open Finset

lemma rounded (m j : ℕ) (u : 0 < j) :
    (((m/j+1)^2:ℕ):ℝ) ≤ 11/10*((m:ℝ)/j)^2 + 11 := by
  have p : 0 < (j:ℝ) := by exact_mod_cast u
  have b : ((m/j:ℕ):ℝ) ≤ (m:ℝ)/j := (le_div_iff₀ p).mpr (by exact_mod_cast Nat.div_mul_le_self m j)
  push_cast
  apply (pow_le_pow_left₀ (show (0:ℝ) ≤ (↑(m/j:ℕ):ℝ)+1 by positivity)
    (add_le_add_right b 1) 2).trans
  nlinarith [sq_nonneg ((m:ℝ)/j-10)]

lemma decay (m : ℝ) (j : ℕ) (u : 0 < j) :
    (m/((j:ℝ)+1))^2 ≤ m^2 / j - m^2 / ((j:ℝ)+1) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast u
  rw [div_pow,div_sub_div _ _ p.ne' (show (j:ℝ)+1 ≠ 0 by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg m) p.le]

lemma sum_round (m n : ℕ) :
    ((∑ i ∈ range (n+1), (m/(i+2)+1)^2 : ℕ):ℝ) ≤
      11/10 * (3/4*(m:ℝ)^2 - (m:ℝ)^2/((n:ℝ)+2)) + 11*((n:ℝ)+1) := by
  induction n with
  | zero =>
    rw [zero_add,sum_range_one]
    have t := rounded m (0+2) (by decide)
    norm_num at t ⊢
    linarith
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add]
    have t := rounded m (n+1+2) (by omega)
    rw [Nat.cast_add (n+1) 2,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at t
    have s := decay m (n+2) (by omega)
    rw [Nat.cast_add,Nat.cast_ofNat] at s
    rw [Nat.cast_succ]
    rw [show (n:ℝ)+1+2=n+2+1 by ring] at t ⊢
    linarith

theorem tail (m : ℕ) (h : 400 ≤ m) :
    20 * (∑ i ∈ range (m-1), (m/(i+2)+1)^2) ≤ 18*m^2 := by
  have g := sum_round m (m-2)
  rw [show m-2+1=m-1 by omega,Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat] at g
  have u : 400 ≤ (m:ℝ) := by exact_mod_cast h
  have s : 0 ≤ (m:ℝ)^2/((m:ℝ)-2+2) := div_nonneg (sq_nonneg _) (by linarith)
  have t : (20:ℝ)*((∑ i ∈ range (m-1), (m/(i+2)+1)^2 : ℕ):ℝ) ≤ 18*(m:ℝ)^2 := by
    nlinarith
  exact_mod_cast t

end Heal.Split

/-! ## Divisor -/

namespace Heal.Split
open Finset

def hits (r m p z : ℕ) := univ.filter (fun i : Fin m => p ∣ z+r*i.val)
def exception (r m u v p : ℕ) : Finset (Fin m × Fin m) :=
  if p.Prime ∧ p ≠ r then hits r m p u ×ˢ hits r m p v else ∅

variable {r m u v p : ℕ} [hr : Fact r.Prime]
lemma hits_card (m z : ℕ) (h : p.Prime) (g : p ≠ r) :
    (hits r m p z).card ≤ m/p+1 := by
  let f (d : Fin m) : Fin (m/p+1) :=
    ⟨d.val/p,Nat.lt_succ_of_le (Nat.div_le_div_right d.isLt.le)⟩
  have i : Set.InjOn f (hits r m p z) := by
    intro d a e b t
    have q : d.val/p=e.val/p := congrArg Fin.val t
    have s := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp a).2
    have l := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp b).2
    have c := (Nat.coprime_primes h hr.out).mpr g
    have w : d.val%p=e.val%p := Nat.ModEq.cancel_left_of_coprime c
      (Nat.ModEq.add_left_cancel' z (s.trans l.symm))
    exact Fin.ext (by rw [← Nat.mod_add_div d.val p,← Nat.mod_add_div e.val p,q,w])
  exact (card_image_of_injOn i).symm.le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))

lemma exception_card (m u v p : ℕ) : (exception r m u v p).card ≤ (m/p+1)^2 := by
  unfold exception
  split
  · rename_i t
    rw [card_product,pow_two]
    exact Nat.mul_le_mul (hits_card m u t.1 t.2) (hits_card m v t.1 t.2)
  simp

def smalls (r m u v : ℕ) := (range (m-1)).biUnion fun i => exception r m u v (i+2)
def bigs (r m u v n : ℕ) := (range r).biUnion fun i =>
  if m < n/(i+1) then exception r m u v (n/(i+1)) else ∅

lemma smalls_card (u v : ℕ) (e : 400 ≤ m) : 20*(smalls r m u v).card ≤ 18*m^2 := by
  apply le_trans _ (tail _ e)
  exact Nat.mul_le_mul_left _ (card_biUnion_le.trans
    (sum_le_sum fun i _ => exception_card _ _ _ _))

lemma bigs_card (m u v n : ℕ) : (bigs r m u v n).card ≤ r := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ range r, 1 := by
      apply sum_le_sum
      intro i _
      split
      · rename_i e
        exact (exception_card _ _ _ _).trans_eq (by rw [Nat.div_eq_of_lt e];rfl)
      simp
    _ = r := by simp

omit hr in
lemma covered {n : ℕ} (e : n < r*m) (a : p.Prime) (b : p ≠ r) (h : p ∣ n)
    (l : 0 < n) {d : Fin m × Fin m}
    (s : p ∣ u+r*d.1.val) (t : p ∣ v+r*d.2.val) :
    d ∈ smalls r m u v ∪ bigs r m u v n := by
  have w : d ∈ exception r m u v p := by simp [exception,a,b,hits,s,t]
  by_cases g : p ≤ m
  · have q := a.two_le
    exact mem_union_left _ (mem_biUnion.mpr ⟨p-2,mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel q]⟩)
  have q : 0 < n/p := Nat.div_pos (Nat.le_of_dvd l h) a.pos
  have z : n/p < r := by
    apply (Nat.div_lt_iff_lt_mul a.pos).mpr
    exact e.trans_le (Nat.mul_le_mul_left _ (by omega))
  have y : n/(n/p) = p := by
    nth_rw 1 [← Nat.mul_div_cancel' h]
    exact Nat.mul_div_cancel _ q
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨n/p-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel q,y,if_pos (by omega)]
  exact w

end Heal.Split

/-! ## Primitive -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section

lemma primitive_or_prime (a b c : ℕ) (g : ¬ Prim ⟨a,b,c⟩) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  let d := Nat.gcd a b
  have n : Nat.gcd d c ≠ 1 := by
    intro e
    apply g
    refine ⟨Nat.gcdA a b * Nat.gcdA d c, Nat.gcdB a b * Nat.gcdA d c, Nat.gcdB d c,?_⟩
    have h := Nat.gcd_eq_gcd_ab d c
    rw [e,Nat.cast_one] at h
    change _ * (a:ℤ) + _ * (b:ℤ) + _ * (c:ℤ) = 1
    rw [h,show (d:ℤ) = _ from Nat.gcd_eq_gcd_ab a b]
    ring
  obtain ⟨p,u,v⟩ := Nat.exists_prime_and_dvd n
  obtain ⟨x,y⟩ := Nat.dvd_gcd_iff.mp v
  exact ⟨p,u,(Nat.dvd_gcd_iff.mp x).1,(Nat.dvd_gcd_iff.mp x).2,y⟩

def allowed (x : Col ℤ) := 0 < x.a ∧ Prim x

variable {r m : ℕ} [hr : Fact r.Prime]

def tripleLift (x : Col (ZMod r)) (i : Fin m) (d : Fin m × Fin m) : Col ℤ :=
  ⟨lift x.a i,lift x.u d.1,lift x.v d.2⟩

def goodPair (x : Col (ZMod r)) (i : Fin m) :=
  univ.filter (fun d : Fin m × Fin m => allowed (tripleLift x i d))

lemma pair_density (u : 400 ≤ m) (b : 20*r ≤ m^2) {x : Col (ZMod r)} (v : x ≠ ⟨0,0,0⟩)
    (i : Fin m) (t : 0 < i.val) : m^2 ≤ 20 * (goodPair x i).card := by
  let n := x.a.val + r*i.val
  have k : n < r*m := by
    calc
      _ < r + r*i.val := Nat.add_lt_add_right x.a.val_lt _
      _ = r*(i.val+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ i.isLt
  have l : 0 < n := Nat.add_pos_right _ (Nat.mul_pos hr.out.pos t)
  let A := smalls r m x.u.val x.v.val
  let B := bigs r m x.u.val x.v.val n
  have g : (univ : Finset (Fin m × Fin m)) ⊆ goodPair x i ∪ (A ∪ B) := by
    intro d _
    by_cases e : allowed (tripleLift x i d)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    have s : ¬ Prim (tripleLift x i d) := fun w => e ⟨show 0 < (n:ℤ) by exact_mod_cast l,w⟩
    obtain ⟨p,q,a,j,f⟩ := primitive_or_prime n (x.u.val+r*d.1.val) (x.v.val+r*d.2.val) s
    have y : p ≠ r := by
      intro c
      subst p
      apply v
      have z {y : ZMod r} {k : ℕ} (h : r ∣ y.val+r*k) : y = 0 := by
        simpa [ZMod.natCast_self] using (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr h
      exact (show ∀ w : Col (ZMod r), w.a=0 → w.u=0 → w.v=0 → w=⟨0,0,0⟩ by
        rintro ⟨a,b,c⟩ rfl rfl rfl;rfl) x (z a) (z j) (z f)
    exact mem_union_right _ (covered k q y a l j f)
  have h := (card_le_card g).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le A B) _))
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,← pow_two] at h
  have ha : 20*A.card ≤ 18*m^2 := smalls_card _ _ u
  have hb : B.card ≤ r := bigs_card .. 
  omega

end
end Heal.Split

/-! ## Fraction -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section

variable {r m : ℕ} [hr : Fact r.Prime]

def ind (x : Col ℤ) := if allowed x then (1:ℕ) else 0

lemma fraction (u : 400 ≤ m) (b : 20*r ≤ m^2) {x : Col (ZMod r)} (v : x ≠ ⟨0,0,0⟩) :
    m^3 ≤ 40 * ∑ d : Fin m × Fin m × Fin m, ind (tripleLift x d.1 d.2) := by
  rw [Fintype.sum_prod_type]
  simp only [Prod.fst,Prod.snd]
  let T := (univ : Finset (Fin m)).erase ⟨0,by omega⟩
  have l : T.card = m-1 := by simp [T]
  have g (i : Fin m) (h : i ∈ T) :
      m^2 ≤ 20 * ∑ d : Fin m × Fin m, ind (tripleLift x i d) := by
    have e : 0 < i.val := Nat.pos_of_ne_zero (fun a => (mem_erase.mp h).1 (Fin.ext a))
    have q := pair_density u b v i e
    unfold ind
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact q
  have w := sum_le_sum g
  rw [sum_const,smul_eq_mul,l,← mul_sum] at w
  have h := w.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))
  calc
    m^3 = m*m^2 := by ring
    _ ≤ 2*(m-1)*m^2 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [mul_assoc];omega

lemma fraction_aux (u : 400 ≤ m) (b : 20*r ≤ m^2) {x : Col (ZMod r)} (v : x ≠ ⟨0,0,0⟩)
    (k : ℕ) (g : k=m) : k*m^2 ≤ 40 * ∑ d : Fin k × Fin m × Fin m,
      ind ⟨lift x.a d.1,lift x.u d.2.1,lift x.v d.2.2⟩ := by
  subst k
  rw [show m*m^2 = m^3 by ring]
  exact fraction u b v

namespace Params
variable (s : Params r) (t : Code r)
def digit_sum (j : Site) (z : ZMod r) := ∑ d, ind (s.raw t j z d)

lemma fraction_local (j : Site) {z : ZMod r} (v : z ≠ 0)
    (u : 400 ≤ s.m j) (b : 20*r ≤ s.m j ^2) :
    s.size j ≤ 40 * s.digit_sum t j z := by
  by_cases a : flat j
  · have h (d : s.Digit j) : ind (s.raw t j z d) = 1 :=
      if_pos ⟨by rw [s.raw_fixed t j a];decide,s.auto_flat t _ a z d⟩
    simp only [digit_sum,h,sum_const,card_univ,card_digit,smul_eq_mul,mul_one]
    omega
  have n : s.localF t j z ≠ ⟨0,0,0⟩ := (t.T j).nonzero (A_ne _ v)
  exact fraction_aux u b n (slots j (s.m j)) (if_neg a)

end Params
end
end Heal.Split

/-! ## Density -/

namespace Heal.Split
open Finset
open scoped Classical
noncomputable section

variable {r m : ℕ} [hr : Fact r.Prime] {s : Params r}

namespace Params
variable (s : Params r) (t : Code r)
def safe (p : Point (ZMod r)) := univ.filter fun w : s.Word =>
  ∀ j, allowed (s.raw t j (coord j p) (w j))

theorem safe_admissible {p : Point (ZMod r)} {w : s.Word} (e : w ∈ s.safe t p) :
    s.Admissible t p w := fun j => ((mem_filter.mp e).2 j).2

lemma count_safe (p : Point (ZMod r)) :
    (s.safe t p).card = ∏ j, s.digit_sum t j (coord j p) := by
  have h (w : s.Word) : (∏ j, ind (s.raw t j (coord j p) (w j))) =
      if ∀ j, allowed (s.raw t j (coord j p) (w j)) then 1 else 0 := by
    split
    · rename_i v
      exact prod_eq_one (fun j _ => if_pos (v j))
    rename_i v
    obtain ⟨j,e⟩ := not_forall.mp v
    exact prod_eq_zero (mem_univ j) (if_neg e)
  unfold digit_sum
  rw [Fintype.prod_sum]
  simp only [h,← sum_filter,sum_const,smul_eq_mul,mul_one,safe]

theorem density {S : Finset (ZMod r)} (a : Alphabet S) {p : Point (ZMod r)} (g : Grid S p)
    (u : ∀ j, 400 ≤ s.m j ∧ 20*r ≤ s.m j ^2) :
    s.F ≤ 40^7 * (s.safe t p).card := by
  have h (j : Site) := s.fraction_local t j (a.nz (g.atSite j)) (u j).1 (u j).2
  have l := prod_le_prod' (s:=univ) (fun j _ => h j)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← count_safe] at l
  exact l

end Params

omit hr in
lemma small_side (b : 160000 ≤ r) {m : ℕ} (h : r^5 ≤ m^6) :
    400 ≤ m ∧ 20*r ≤ m^2 := by
  have t : 20*r ≤ m^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_right (r^3) (show 20^3 ≤ r^2 by nlinarith)).trans
      ((show r^2*r^3 = r^5 by ring).le.trans h)
  exact ⟨by nlinarith,t⟩

theorem Schedule.density (h : Schedule s m) (b : 160000 ≤ r)
    {S : Finset (ZMod r)} (a : Alphabet S) {p : Point (ZMod r)} (g : Grid S p) (t : Code r) :
    s.F ≤ 40^7 * (s.safe t p).card := by
  apply s.density t a g
  intro j
  apply small_side b
  rw [h.lengths]
  have cases7 : ∀ j : Site, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by decide
  rcases cases7 j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact h.ceilLower | exact (show r^5 ≤ r^6 from Nat.pow_le_pow_right (by omega) (by decide))

theorem Uniform.density (h : Uniform s m) (b : 160000 ≤ r)
    {S : Finset (ZMod r)} (a : Alphabet S) {p : Point (ZMod r)} (g : Grid S p) (t : Code r) :
    s.F ≤ 40^7 * (s.safe t p).card := by
  apply s.density t a g
  intro j
  rw [h.same]
  exact small_side b (h.grows 5 (by decide))

end
end Heal.Split

/-! ## Core -/

namespace Heal.Split
variable {r : ℕ} [hr : Fact r.Prime] {s : Params r} {S : Finset (ZMod r)}

theorem log_rank (h : Uniform s (width r)) (a : Alphabet S)
    (u : r-1 ≤ 90*S.card) (t : Code r) :
    Real.log r * (↑(r^2 * constantTotal s S t : ℕ):ℝ) ≤
      ↑((23041^7 * 8554^2) * (S.card^2 * s.F)^3 : ℕ) := by
  have v : (r:ℝ)^16 * Real.log r ≤ (s.F:ℝ) := by
    rw [h.volume,Nat.cast_pow]
    exact (width_bounds s.large).2.2.1
  have q : (s.F:ℝ) * ↑(r^2 * constantTotal s S t : ℕ) ≤
      (r:ℝ)^16 * ↑((23041^7 * 8554^2) * (S.card^2 * s.F)^3 : ℕ) := by
    exact_mod_cast constant_rank h a u t
  apply le_of_mul_le_mul_left _ (pow_pos (by exact_mod_cast hr.out.pos : (0:ℝ)<r) 16)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right v (by positivity)).trans q

lemma special_iff (b : (30:ZMod r) ≠ 0) (a : Alphabet S) {x y : ZMod r}
    (u : x ∈ S) (v : y ∈ S) :
    parallel (special x) (special y) ↔ x=y := by
  refine ⟨special_parallel b a u v,?_⟩
  rintro rfl
  exact parallel_self _

theorem two_label (b : 160000 ≤ r) (c : r%3=1) :
    ∃ (s : Params r) (S : Finset (ZMod r)), Uniform s (width r) ∧ Alphabet S ∧
      r-1 ≤ 90*S.card ∧ s.F = width r ^17 ∧ Nonempty (Code r) ∧ ∀ t : Code r,
      Function.Injective (s.encode t S) ∧
      (∀ p, Grid S p → s.F ≤ 40^7 * (s.safe t p).card) ∧
      (∀ p : Row (Point (ZMod r)), (∀ i, Grid S (p i)) → ∀ (w : s.Noise) (Y : Row (Col ℤ)),
        s.Orbit (s.matrix t p w) Y → 2*|det Y| ≤ (s.L:ℤ) →
        det Y = s.signed (s.J t p w) ∧ s.refined t p w) ∧
      r^2 * refinedTotal s S t ≤ (23041^7 * 8554^2) * (S.card^2 * s.F)^3 ∧
      Real.log r * (↑(r^2 * constantTotal s S t : ℕ):ℝ) ≤
        ↑((23041^7 * 8554^2) * (S.card^2 * s.F)^3 : ℕ) := by
  obtain ⟨s,S,h,a,d,f,g,e⟩ := uniform_construction (by omega : 30 < r) c
  exact ⟨s,S,h,a,d,f,g,fun t => ⟨(e t).1,fun _ v => h.density b a v t,(e t).2.1,(e t).2.2,
    log_rank h a d t⟩⟩

end Heal.Split

/-! ## Convex -/

namespace Heal.Split.Shell
open Finset
noncomputable section
variable {ι : Type} [Fintype ι]

def energy (θ w : ι → ℝ) := ∑ k, (w k ^2 + θ k * w k)
def square (v w : ι → ℝ) := ∑ k, (v k - w k)^2
def gap (θ v w : ι → ℝ) := square v w - (energy θ v - energy θ w)

lemma gap_self (θ v : ι → ℝ) : gap θ v v = 0 := by simp [gap,square]

lemma gap_eq (θ v w : ι → ℝ) :
    gap θ v w = ∑ k, (2*w k+θ k)*(w k-v k) := by
  simp only [gap,square,energy,← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

lemma system {x y z a b c d e f : ℝ}
    (A : 0 < a) (B : 0 < b) (C : 0 < c) (D : 0 < d) (E : 0 < e) (F : 0 < f)
    (u : y*a+z*b = 0) (v : x*c+z*d = 0) (w : x*e+y*f = 0) : x=0 ∧ y=0 ∧ z=0 := by
  have h : x*(c*b*f+e*a*d)=0 := by linear_combination b*f*v + a*d*w - d*f*u
  have g := (mul_eq_zero.mp h).resolve_right (by positivity)
  rw [g,zero_mul,zero_add] at v w
  exact ⟨g,(mul_eq_zero.mp w).resolve_right F.ne',(mul_eq_zero.mp v).resolve_right D.ne'⟩

lemma affine (θ : ι → ℝ) (w : Row (ι → ℝ)) (n : Row ℤ)
    (u : ∑ i, n i = 0) (v : ∀ k, ∑ i, (n i : ℝ) * w i k = 0) (j : Fin 3) :
    ∑ i, (n i : ℝ) * gap θ (w i) (w j) = 0 := by
  have b : ∑ i, (n i:ℝ) = 0 := by exact_mod_cast u
  simp only [gap_eq,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  simp only [mul_left_comm (n _ : ℝ) (2*w j k+θ k),← mul_sum]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,b,v,zero_mul,sub_zero,mul_zero]

theorem no_relation (θ : ι → ℝ) (w : Row (ι → ℝ)) (n : Row ℤ)
    (u : ∑ i, n i = 0) (v : ∀ k, ∑ i, (n i : ℝ) * w i k = 0)
    (h : ∀ i j, i ≠ j → energy θ (w i)-energy θ (w j) < square (w i) (w j)) :
    n = 0 := by
  have l (i j : Fin 3) (d : i ≠ j) : 0 < gap θ (w i) (w j) := sub_pos.mpr (h i j d)
  have a := affine θ w n u v 0
  have b := affine θ w n u v 1
  have c := affine θ w n u v 2
  simp only [Fin.sum_univ_three,gap_self,mul_zero,zero_add,add_zero] at a b c
  obtain ⟨x,y,z⟩ := system (l 1 0 (by decide)) (l 2 0 (by decide))
    (l 0 1 (by decide)) (l 2 1 (by decide)) (l 0 2 (by decide)) (l 1 2 (by decide)) a b c
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · exact_mod_cast x
  · exact_mod_cast y
  exact_mod_cast z

end
end Heal.Split.Shell

/-! ## Test -/

namespace Heal.Split.Shell
open Finset
noncomputable section

abbrev Axes (ι : Type) := ι ⊕ Fin 3
variable {ι : Type} [Fintype ι]
def pack (m N : ℝ) (d : ι → ℤ) (y : Row ℤ) : Axes ι → ℝ :=
  Sum.elim (fun k => d k/m) (fun i => y i/N)
def move (T : ℝ) (w : Axes ι → ℝ) (b : Row ℤ) : Axes ι → ℝ :=
  Sum.elim (fun k => w (.inl k)) (fun i => w (.inr i) + b i/T)
def length2 (b : Row ℤ) : ℝ := ∑ i, (b i:ℝ)^2
def widthCell (m : ℝ) := 1/(4*m^2)

def passes (m T : ℝ) (θ : Axes ι → ℝ) (k : ℤ) (w : Axes ι → ℝ) :=
  ⌊energy θ w / widthCell m⌋ = k ∧
  ∀ b : Row ℤ, b ≠ 0 → length2 b ≤ (T/m)^2 →
    widthCell m < |energy θ (move T w b) - energy θ w|

lemma cell {T m : ℝ} (a : 0 < m) {θ : Axes ι → ℝ} {w v : Axes ι → ℝ} {k : ℤ}
    (f : passes m T θ k w) (g : passes m T θ k v) :
    |energy θ w - energy θ v| < widthCell m := by
  have b : 0 < widthCell m := by unfold widthCell;positivity
  have h (x : Axes ι → ℝ) (e : passes m T θ k x) :
      (k:ℝ)*widthCell m ≤ energy θ x ∧ energy θ x < ((k:ℝ)+1)*widthCell m := by
    obtain ⟨p,q⟩ := Int.floor_eq_iff.mp e.1
    exact ⟨(le_div_iff₀ b).mp p,(div_lt_iff₀ b).mp q⟩
  obtain ⟨u,v⟩ := h _ f
  obtain ⟨z,t⟩ := h _ g
  rw [abs_lt]
  constructor <;> linarith

lemma diff_square {x y : ℤ} (u : x ≠ y) : (1:ℝ) ≤ ((x:ℝ)-y)^2 := by
  have g : 1 ≤ (x-y)^2 := by
    have w : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr u)
    omega
  exact_mod_cast g

lemma digit_dist {m N : ℝ} (a : 0 < m) {d e : ι → ℤ} (g : d ≠ e) (y z : Row ℤ) :
    widthCell m ≤ square (pack m N d y) (pack m N e z) := by
  classical
  obtain ⟨k,q⟩ := Function.ne_iff.mp g
  apply le_trans _ (single_le_sum (f:=fun i => (pack m N d y i-pack m N e z i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ (.inl k)))
  change widthCell m ≤ ((d k:ℝ)/m-e k/m)^2
  rw [widthCell,← sub_div,div_pow]
  apply le_trans _ (div_le_div_of_nonneg_right (diff_square q) (sq_nonneg m))
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg m])

lemma move_dist (w : Axes ι → ℝ) (T : ℝ) (b : Row ℤ) :
    square (move T w b) w = length2 b/T^2 := by
  rw [square,Fintype.sum_sum_type]
  simp [move,length2,div_pow]
  simp only [div_eq_mul_inv,sum_mul]

end
end Heal.Split.Shell

/-! ## Pass -/

namespace Heal.Split.Shell
open Finset
noncomputable section
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
lemma offset {y z : Row ℤ} {D : ℕ} (_d : 0 < D)
    (l : ∀ j, (D:ℤ) ∣ y j-z j) (u : y ≠ z)
    (m N : ℝ) (w : ι → ℤ) :
    ∃ b : Row ℤ, b ≠ 0 ∧ pack m N w y = move (N/D) (pack m N w z) b := by
  have s : ∀ j, ∃ k, y j - z j = (D:ℤ) * k := l
  choose b e using s
  refine ⟨b,?_,?_⟩
  · intro h
    apply u
    funext i
    have g := e i
    rw [h,Pi.zero_apply,mul_zero] at g
    exact sub_eq_zero.mp g
  funext j
  cases j with
  | inl i => rfl
  | inr i =>
    change (y i:ℝ)/N = (z i:ℝ)/N + (b i:ℝ)/(N/D)
    have t : (y i:ℝ)-z i=(D:ℝ)*b i := by exact_mod_cast e i
    rw [div_div_eq_mul_div,← add_div,sub_eq_iff_eq_add.mp t]
    ring

lemma spread {T m : ℝ} (a : 0 < m) (c : 0 < T)
    {θ : Axes ι → ℝ} {w v : Axes ι → ℝ} {k : ℤ}
    (f : passes m T θ k w) (g : passes m T θ k v)
    (d : ∃ b, b ≠ 0 ∧ w = move T v b) :
    widthCell m ≤ square w v := by
  obtain ⟨b,n,rfl⟩ := d
  by_contra! e
  rw [move_dist,div_lt_iff₀ (by positivity : 0<T^2)] at e
  have q : length2 b ≤ (T/m)^2 := by
    apply e.le.trans
    rw [widthCell,div_pow,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg T) (by positivity) (by nlinarith [sq_nonneg m])
  exact (not_lt.mpr (g.2 b n q).le) (cell a f g)

theorem test {m N : ℝ} {D : ℕ} (a : 0 < m) (b : 0 < N) (c : 0 < D)
    {θ : Axes ι → ℝ} {k : ℤ} (d : Row (ι → ℤ)) (y : Row (Row ℤ))
    (i : Function.Injective y) (l : ∀ s t, d s = d t → ∀ j, (D:ℤ) ∣ y s j-y t j)
    (f : ∀ s, passes m (N/D) θ k (pack m N (d s) (y s))) (n : Row ℤ)
    (u : ∑ i, n i = 0) (v : ∀ j, ∑ i, n i * d i j = 0) (w : ∀ j, ∑ i, n i * y i j = 0) :
    n = 0 := by
  apply no_relation θ (fun s => pack m N (d s) (y s)) n u
  · intro j
    cases j with
    | inl j =>
      change ∑ i, (n i:ℝ)*((d i j:ℝ)/m) = 0
      simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,← Int.cast_mul,← Int.cast_sum,v,Int.cast_zero,zero_mul]
    | inr j =>
      change ∑ i, (n i:ℝ)*((y i j:ℝ)/N) = 0
      simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,← Int.cast_mul,← Int.cast_sum,w,Int.cast_zero,zero_mul]
  intro s t e
  apply (lt_of_le_of_lt (le_abs_self _) (cell a (f s) (f t))).trans_le
  by_cases q : d s = d t
  · exact spread a (by positivity) (f s) (f t) (by
      rw [q]
      exact offset c (l s t q) (i.ne e) m N (d t))
  exact digit_dist a q _ _

end
end Heal.Split.Shell

/-! ## Keys -/

namespace Heal.Split.Shell
open Finset
noncomputable section

abbrev DigitIndex := (j : Site) × Fin (dim j)
lemma dimension : Fintype.card (Axes DigitIndex) = 20 := by
  rw [Fintype.card_sum,Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_succ]
  rfl

variable {r : ℕ} (s : Params r)
def digits (d : s.Word) (i : DigitIndex) : ℤ :=
  let z := d i.1
  if i.2.val = 0 then z.2.1.val else if i.2.val = 1 then z.2.2.val else z.1.val

lemma digits_injective : Function.Injective (digits s) := by
  intro v w g
  funext j
  have a : 1 < dim j := by unfold dim;split <;> decide
  have u : (v j).2.1 = (w j).2.1 := by
    have h : ((v j).2.1.val:ℤ) = (w j).2.1.val := congrFun g ⟨j,⟨0,by omega⟩⟩
    exact Fin.ext (Int.ofNat_inj.mp h)
  have t : (v j).2.2 = (w j).2.2 := by
    have h : ((v j).2.2.val:ℤ) = (w j).2.2.val := congrFun g ⟨j,⟨1,a⟩⟩
    exact Fin.ext (Int.ofNat_inj.mp h)
  refine Prod.ext (Fin.ext ?_) (Prod.ext u t)
  by_cases c : flat j
  · have b := (v j).1.isLt
    have e := (w j).1.isLt
    have p : slots j (s.m j) = 1 := if_pos c
    omega
  have h : ((v j).1.val:ℤ) = (w j).1.val :=
    congrFun g ⟨j,⟨2,by rw [dim,if_neg c];decide⟩⟩
  exact Int.ofNat_inj.mp h

def vec (x : Col ℤ) : Row ℤ := ![x.a,x.u,x.v]
lemma vec_injective : Function.Injective vec := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ g
  exact Col.mk.injEq .. |>.mpr ⟨congrFun g 0,congrFun g 1,congrFun g 2⟩

lemma cast_vec {q : ℕ} {x y : Col ℤ} (h : cast q x = cast q y) (j : Fin 3) :
    (q:ℤ) ∣ vec x j - vec y j := by
  simp only [cast,Col.mk.injEq] at h
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  rcases cases3 j with rfl|rfl|rfl
  · exact h.1.symm
  · exact h.2.1.symm
  exact h.2.2.symm

variable [hr : Fact r.Prime] {s} {t : Code r} {p : Point (ZMod r)} {w : s.Noise}
    {Y : Row (Col ℤ)} {q : ℕ}

def word (w : s.Noise) (i : Fin 3) : s.Word := fun j => w j i

lemma compatibility (g : s.Orbit (s.matrix t (fun _ => p) w) Y)
    (c : s.h.Coprime q) (k : ∀ i l, cast q (Y i) = cast q (Y l))
    (i l : Fin 3) (e : digits s (word w i) = digits s (word w l)) (j : Fin 3) :
    ((s.h*q:ℕ):ℤ) ∣ vec (Y i) j - vec (Y l) j := by
  obtain ⟨G,_,v⟩ := g
  have d : s.matrix t (fun _ => p) w i = s.matrix t (fun _ => p) w l :=
    congrArg (s.source t p) (digits_injective s e)
  have f : cast s.h (Y i) = cast s.h (Y l) := by rw [v i,v l,d]
  rw [Nat.cast_mul]
  exact c.isCoprime.mul_dvd (cast_vec f j) (cast_vec (k i l) j)

theorem lemma6 {m : ℕ} {N : ℝ} (a : 0 < m) (b : 0 < N) (v : 0 < q)
    (g : s.Orbit (s.matrix t (fun _ => p) w) Y)
    (c : s.h.Coprime q) (k : ∀ i l, cast q (Y i) = cast q (Y l)) (d : Function.Injective Y)
    (θ : Axes DigitIndex → ℝ) (color : ℤ)
    (f : ∀ i, passes m (N/((s.h*q:ℕ):ℝ)) θ color (pack m N (digits s (word w i)) (vec (Y i))))
    (n : Row ℤ) (x : ∑ i, n i = 0) (y : ∀ j, ∑ i, n i * vec (Y i) j = 0)
    (z : ∀ j, ∑ i, n i * digits s (word w i) j = 0) : n = 0 := by
  have u : 0 < s.h*q := Nat.mul_pos (Nat.mul_pos hr.out.pos s.Lpos) v
  exact test (by exact_mod_cast a : (0:ℝ)<m) b u (fun i => digits s (word w i))
    (fun i => vec (Y i)) (vec_injective.comp d) (compatibility g c k) f n x z y

end
end Heal.Split.Shell

/-! ## Frame -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section

variable {K : Type}
def asTriple : Col K ≃ K × K × K where
  toFun v := (v.a,v.u,v.v)
  invFun v := ⟨v.1,v.2.1,v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance colFinite [Fintype K] : Fintype (Col K) := Fintype.ofEquiv _ asTriple.symm

lemma col_ext {x y : Col K} (a : x.a=y.a) (u : x.u=y.u) (v : x.v=y.v) : x=y :=
  asTriple.injective (Prod.ext a (Prod.ext u v))

variable [CommRing K]
abbrev Frame (K : Type) := Row (Col K)
abbrev SL (K : Type) [CommRing K] := {G : Frame K // det G=1}

def one : SL K := ⟨![⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩],by simp [det,alt]⟩
instance someSL : Nonempty (SL K) := ⟨one⟩

def act (G X : Frame K) : Frame K := fun i => mult G (X i)

lemma act_one (X : Frame K) : act one.val X = X := by
  funext i
  simp [act,mult,one]

lemma assoc (G H : Frame K) (x : Col K) :
    mult (act G H) x = mult G (mult H x) := by
  apply col_ext <;> simp only [mult,act] <;> ring

lemma compose (G H X : Frame K) : act (act G H) X = act G (act H X) :=
  funext fun i => assoc G H (X i)

def cross3 (x y : Col K) : Col K := ⟨x.u*y.v-y.u*x.v,y.a*x.v-x.a*y.v,x.a*y.u-y.a*x.u⟩
def dot (x y : Col K) : K := x.a*y.a+x.u*y.u+x.v*y.v
def adj (X : Frame K) (y : Col K) : Col K :=
  ⟨dot (cross3 (X 1) (X 2)) y,dot (cross3 (X 2) (X 0)) y,dot (cross3 (X 0) (X 1)) y⟩

def scaleCol (d : K) (v : Col K) : Col K := ⟨d*v.a,d*v.u,d*v.v⟩

lemma left_adj (X : Frame K) (y : Col K) : adj X (mult X y) = scaleCol (det X) y := by
  apply col_ext <;> simp only [adj,dot,cross3,mult,scaleCol,det,alt] <;> ring

lemma mul_inj (G : SL K) : Function.Injective (mult G.val) := by
  intro x y e
  have t := congrArg (adj G.val) e
  rw [left_adj,left_adj,G.property] at t
  simp only [scaleCol,one_mul] at t
  exact t

lemma act_inj (G : SL K) : Function.Injective (act G.val) :=
  fun _ _ e => funext fun i => mul_inj G (congrFun e i)

def product (G H : SL K) : SL K :=
  ⟨act G.val H.val,by unfold act;rw [det_mult,G.property,H.property,mul_one]⟩

def translate [Fintype K] (G : SL K) : Equiv.Perm (SL K) :=
  Equiv.ofBijective (product G) (Finite.injective_iff_bijective.mp (fun _ _ e =>
    Subtype.ext (act_inj G (congrArg Subtype.val e))))

end
end Heal.Split.Action

/-! ## Orbit -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section

variable {K : Type} [CommRing K] [Fintype K]
def orbit (X : Frame K) : Finset (Frame K) := univ.image (fun G : SL K => act G.val X)
def count (X Y : Frame K) : ℕ := ∑ G : SL K, if act G.val X = Y then 1 else 0

lemma mem_orbit (X Y : Frame K) : Y ∈ orbit X ↔ ∃ G : SL K, act G.val X = Y := by
  simp [orbit]
lemma self_mem (X : Frame K) : X ∈ orbit X := (mem_orbit ..).mpr ⟨one,act_one _⟩
lemma orbit_pos (X : Frame K) : 0 < (orbit X).card := card_pos.mpr ⟨_,self_mem _⟩
lemma count_off {X Y : Frame K} (h : Y ∉ orbit X) : count X Y = 0 :=
  sum_eq_zero fun G _ => if_neg (fun g => h ((mem_orbit ..).mpr ⟨G,g⟩))

lemma same_count {X Y : Frame K} (h : Y ∈ orbit X) : count X Y = count X X := by
  obtain ⟨G,rfl⟩ := (mem_orbit ..).mp h
  unfold count
  rw [← Equiv.sum_comp (translate G) (fun H => if act H.val X = act G.val X then (1:ℕ) else 0)]
  apply sum_congr rfl
  intro H _
  change (if act (act G.val H.val) X = act G.val X then 1 else 0) = _
  simp only [compose,(act_inj G).eq_iff]

lemma orbit_card (X : Frame K) : (orbit X).card * count X X = Fintype.card (SL K) := by
  have g : (∑ Y ∈ orbit X, count X Y) = (orbit X).card * count X X := by
    rw [sum_congr (s₂:=orbit X) (g:=fun _ => count X X) rfl fun _ h => same_count h,sum_const,
      smul_eq_mul]
  rw [← g]
  unfold count
  rw [sum_comm]
  have e (G : SL K) : act G.val X ∈ orbit X := (mem_orbit ..).mpr ⟨G,rfl⟩
  simp [e]

lemma probability (X Y : Frame K) :
    (count X Y:ℝ)/Fintype.card (SL K) = if Y ∈ orbit X then (1:ℝ)/(orbit X).card else 0 := by
  by_cases a : Y ∈ orbit X
  · rw [if_pos a,same_count a,div_eq_div_iff (by positivity) (by exact_mod_cast
      (orbit_pos X).ne'),one_mul,mul_comm]
    exact_mod_cast orbit_card X
  rw [if_neg a,count_off a,Nat.cast_zero,zero_div]

lemma on_mean (X Y : Frame K) (w : ℝ) :
    (∑ G : SL K, if act G.val X = Y then w else 0) / Fintype.card (SL K) =
      if Y ∈ orbit X then w/(orbit X).card else 0 := by
  have h : (∑ G : SL K, if act G.val X = Y then w else 0) = w * (count X Y:ℝ) := by
    unfold count
    rw [Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp [div_eq_mul_inv]
  rw [h,mul_div_assoc,probability]
  split <;> simp [div_eq_mul_inv]

end
end Heal.Split.Action

/-! ## Law -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section

variable {K : Type} [CommRing K] {α : Type}

/-- Success weight for the unique compatible assignment, if any. -/
def scoreAt (E : α → Col K) (Y : Frame K) (A : Row α → Prop) (f : Row α → ℝ)
    (G : SL K) : ℝ :=
  if z : ∃ x : Row α, A x ∧ act G.val (E ∘ x) = Y then f z.choose else 0

variable [Fintype α]

lemma unique_score {E : α → Col K} (g : Function.Injective E)
    (Y : Frame K) (A : Row α → Prop) (f : Row α → ℝ) (G : SL K) :
    scoreAt E Y A f G = ∑ x : Row α, if act G.val (E ∘ x) = Y then
      (if A x then f x else 0) else 0 := by
  unfold scoreAt
  split
  · rename_i z
    obtain ⟨a,b⟩ := z.choose_spec
    rw [sum_eq_single z.choose,if_pos b,if_pos a]
    · intro x _ e
      apply if_neg
      intro h
      have t := act_inj G (h.trans b.symm)
      exact e (funext fun i => g (congrFun t i))
    simp
  rename_i z
  symm
  apply sum_eq_zero
  intro x _
  split
  · rename_i h
    exact if_neg (fun a => z ⟨x,a,h⟩)
  rfl

variable [Fintype K]
theorem average {E : α → Col K} (g : Function.Injective E)
    (Y : Frame K) (A : Row α → Prop) (f : Row α → ℝ) :
    (∑ G : SL K, scoreAt E Y A f G) / Fintype.card (SL K) =
      ∑ x : Row α, if Y ∈ orbit (E ∘ x) then
        (if A x then f x else 0) / (orbit (E ∘ x)).card else 0 := by
  simp only [unique_score g]
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← div_eq_mul_inv,on_mean]

/-- Equation (17) with arbitrary conditional cap probability and final-test weights. -/
theorem equation17 [Nonempty α] {E : α → Col K} (g : Function.Injective E)
    (Y : Frame K) (A : Row α → Prop) (f : Row α → ℝ)
    (q M C : ℝ) (b : q ≠ 0) (c : M ≠ 0) :
    C * ((∑ G : SL K, scoreAt E Y A f G) / Fintype.card (SL K)) =
      ((Fintype.card α:ℝ)^3 / (q^3*M^3)) * (q^3*C) *
      ((∑ x : Row α, if A x ∧ Y ∈ orbit (E ∘ x) then
        (M^3*f x)/(orbit (E ∘ x)).card else 0)/(Fintype.card α:ℝ)^3) := by
  have z : (Fintype.card α:ℝ) ≠ 0 := by positivity
  rw [average g,div_eq_mul_inv (∑ x : Row α, _),sum_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases a : A x <;> by_cases d : Y ∈ orbit (E ∘ x) <;> simp [a,d]
  simp only [div_eq_mul_inv,mul_inv_rev]
  symm
  calc
    _ = C * (f x * ((orbit (E ∘ x)).card:ℝ)⁻¹) *
        (q^3*(q^3)⁻¹) * (M^3*(M^3)⁻¹) *
        ((Fintype.card α:ℝ)^3*((Fintype.card α:ℝ)^3)⁻¹) := by ring
    _ = _ := by
      rw [mul_inv_cancel₀ (pow_ne_zero _ b),mul_inv_cancel₀ (pow_ne_zero _ c),
        mul_inv_cancel₀ (pow_ne_zero _ z),mul_one,mul_one,mul_one]

end
end Heal.Split.Action

/-! ## Concrete -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section

variable {r : ℕ} [hr : Fact r.Prime]
def liftFrame {n : ℕ} (X : Frame (ZMod n)) : Frame ℤ :=
  fun i => ⟨(X i).a.val,(X i).u.val,(X i).v.val⟩

lemma lift_ok {n : ℕ} [NeZero n] (X : Frame (ZMod n)) (i : Fin 3) :
    cast n (liftFrame X i) = X i := by simp [cast,liftFrame]

def modFrame (n : ℕ) (X : Frame ℤ) := fun i => cast n (X i)

variable (s : Params r) (t : Code r)
instance hne : NeZero s.h := ⟨(Nat.mul_pos hr.out.pos s.Lpos).ne'⟩

lemma orbit_iff (X Y : Frame ℤ) :
    modFrame s.h Y ∈ orbit (modFrame s.h X) ↔ s.Orbit X Y := by
  rw [mem_orbit]
  constructor
  · rintro ⟨G,e⟩
    refine ⟨liftFrame G.val,?_,fun i => ?_⟩
    · rw [det_cast]
      simp only [lift_ok,G.property]
    rw [shift_cast]
    simp only [lift_ok]
    exact (congrFun e i).symm
  rintro ⟨G,g,h⟩
  rw [det_cast] at g
  refine ⟨⟨modFrame s.h G,g⟩,funext fun i => ?_⟩
  have v := h i
  rw [shift_cast] at v
  exact v.symm

theorem restrict_orbit {p : Row (Point (ZMod r))} (w : s.Noise) (Y : Frame ℤ)
    (u : nz (xs p)) (v : nz (ys p)) (b : 2*|det Y| ≤ (s.L:ℤ))
    (e : modFrame s.h Y ∈ orbit (modFrame s.h (s.matrix t p w))) :
    det Y = s.signed (s.J t p w) ∧ s.refined t p w := by
  have a := (orbit_iff s _ _).mp e
  exact ⟨Params.actual (s.realizes t p w) a b,Params.necessary (s.realizes t p w) a b u v⟩

variable (S : Finset (ZMod r))
def permitted (x : Row (s.Key S)) :=
  ∀ i, s.Admissible t ((x i).1.1.val,(x i).1.2.val) (x i).2

def Law {K α : Type} [CommRing K] [Fintype K] [Fintype α] (E : α → Col K)
    (Y : Frame K) (A : Row α → Prop) (f : Row α → ℝ) (q M C : ℝ) : Prop :=
    C * ((∑ G : SL K, scoreAt E Y A f G) / Fintype.card (SL K)) =
      ((Fintype.card α:ℝ)^3 / (q^3*M^3)) * (q^3*C) *
      ((∑ x : Row α, if A x ∧ Y ∈ orbit (E ∘ x) then
        (M^3*f x)/(orbit (E ∘ x)).card else 0)/(Fintype.card α:ℝ)^3)

lemma law_of_injective {K α : Type} [CommRing K] [Fintype K] [Fintype α] [Nonempty α]
    (E : α → Col K) (g : Function.Injective E) (Y : Frame K) (A : Row α → Prop)
    (f : Row α → ℝ) (q M C : ℝ) (b : q ≠ 0) (c : M ≠ 0) : Law E Y A f q M C :=
  equation17 g Y A f q M C b c

theorem source_law (a : Alphabet S) (d : S.Nonempty) (Y : Frame ℤ) (f : Row (s.Key S) → ℝ)
    (q M C : ℝ) (b : q ≠ 0) (c : M ≠ 0) :
    Law (s.encode t S) (modFrame s.h Y) (permitted s t S) f q M C := by
  have e : Fintype.card (s.Key S) = S.card^2*s.F := by
    simp [Params.Key,pow_two,s.card_word]
  have p : 0 < s.F :=
    prod_pos fun j _ => Nat.mul_pos (by unfold slots;split;decide;exact s.pos j) (pow_pos (s.pos j) _)
  letI : Nonempty (s.Key S) := Fintype.card_pos_iff.mp (by
    rw [e]
    exact Nat.mul_pos (pow_pos (card_pos.mpr d) _) p)
  exact law_of_injective _ (s.injective t S a) (modFrame s.h Y) (permitted s t S) f q M C b c

end
end Heal.Split.Action

/-! ## Basis -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K]

lemma finish_pair {x y : Col K} (a : ¬ parallel x y) :
    ∃ z : Col K, det ![x,y,z] = 1 := by
  by_cases b : x.a*y.u-y.a*x.u = 0
  · by_cases c : x.a*y.v-y.a*x.v = 0
    · have d : x.u*y.v-y.u*x.v ≠ 0 := fun e => a ⟨⟨b,c⟩,e⟩
      exact ⟨⟨(x.u*y.v-y.u*x.v)⁻¹,0,0⟩,by rw [cross]; simp [d]⟩
    exact ⟨⟨0,-(x.a*y.v-y.a*x.v)⁻¹,0⟩,by rw [cross];simp [c]⟩
  exact ⟨⟨0,0,(x.a*y.u-y.a*x.u)⁻¹⟩,by rw [cross];simp [b]⟩

lemma first_pair {x : Col K} (a : x ≠ ⟨0,0,0⟩) : ∃ y : Col K, ¬ parallel x y := by
  by_cases b : x.a = 0
  · by_cases c : x.u = 0
    · have d : x.v ≠ 0 := fun h => a (col_ext b c h)
      exact ⟨⟨1,0,0⟩,by simp [parallel,dep,d]⟩
    exact ⟨⟨1,0,0⟩,by simp [parallel,dep,c]⟩
  exact ⟨⟨0,1,0⟩,by simp [parallel,dep,b]⟩

variable [Fintype K]

lemma right_cancel (X : Frame K) (x : det X ≠ 0) {G H : Frame K}
    (g : act G X = act H X) : G=H := by
  have i : Function.Injective (mult X) := by
    intro a b e
    have q := congrArg (adj X) e
    rw [left_adj,left_adj] at q
    exact col_ext (mul_left_cancel₀ x (congrArg Col.a q)) (mul_left_cancel₀ x (congrArg Col.u q))
      (mul_left_cancel₀ x (congrArg Col.v q))
  have u : ∀ y, mult G y = mult H y := by
    intro y
    obtain ⟨v,rfl⟩ := (Finite.injective_iff_surjective.mp i) y
    rw [← assoc,← assoc,g]
  funext j
  rcases cases3 j with rfl|rfl|rfl
  · simpa only [mult,mul_one,mul_zero,zero_add,add_zero] using u ⟨1,0,0⟩
  · simpa only [mult,mul_one,mul_zero,zero_add,add_zero] using u ⟨0,1,0⟩
  simpa only [mult,mul_one,mul_zero,zero_add,add_zero] using u ⟨0,0,1⟩

lemma send_frame (X Y : SL K) : ∃ G : SL K, act G.val X.val = Y.val := by
  have b : Function.Injective (fun G : SL K => product G X) := by
    intro G H e
    exact Subtype.ext (right_cancel _ (by rw [X.property];exact one_ne_zero) (congrArg Subtype.val e))
  obtain ⟨G,g⟩ := (Finite.injective_iff_surjective.mp b) Y
  exact ⟨G,congrArg Subtype.val g⟩

lemma send_pair {x y a b : Col K} (v : ¬ parallel x y) (w : ¬ parallel a b) :
    ∃ G : SL K, mult G.val x = a ∧ mult G.val y = b := by
  obtain ⟨z,u⟩ := finish_pair v
  obtain ⟨c,t⟩ := finish_pair w
  obtain ⟨G,g⟩ := send_frame (K:=K) ⟨![x,y,z],u⟩ ⟨![a,b,c],t⟩
  exact ⟨G,congrFun g 0,congrFun g 1⟩

lemma send_single {x y : Col K} (v : x ≠ ⟨0,0,0⟩) (w : y ≠ ⟨0,0,0⟩) :
    ∃ G : SL K, mult G.val x = y := by
  obtain ⟨_,a⟩ := first_pair v
  obtain ⟨_,b⟩ := first_pair w
  obtain ⟨G,g,_⟩ := send_pair a b
  exact ⟨G,g⟩

end
end Heal.Split.Action

/-! ## Targets -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K]
abbrev Seed (K : Type) [Field K] := Kˣ × K × K

def first (u : Seed K) : Col K := ⟨u.1,u.2.1,u.2.2⟩
def second (u v : Seed K) : Col K := ⟨v.2.1,(v.1 + v.2.1*u.2.1)/(u.1:K),v.2.2⟩

lemma pivot (u v : Seed K) :
    (first u).a*(second u v).u - (second u v).a*(first u).u = v.1 := by
  simp only [first,second]
  rw [mul_div_cancel₀ _ u.1.ne_zero]
  ring

lemma independent (u v : Seed K) : ¬ parallel (first u) (second u v) :=
  fun e => v.1.ne_zero ((pivot u v).symm.trans e.1.1)

lemma first_inj : Function.Injective (first (K:=K)) :=
  fun _ _ e => Prod.ext (Units.ext (congrArg Col.a e))
    (Prod.ext (congrArg Col.u e) (congrArg Col.v e))

lemma second_inj (u : Seed K) : Function.Injective (second u) := by
  intro x y e
  have g := pivot u x
  rw [e,pivot] at g
  exact Prod.ext (Units.ext g.symm) (Prod.ext (congrArg Col.a e) (congrArg Col.v e))

def last (u v : Seed K) (w : K × K) : Col K :=
  let x := first u
  let y := second u v
  ⟨w.1,w.2,(1 - w.1*(x.u*y.v-y.u*x.v) + w.2*(x.a*y.v-y.a*x.v))/(v.1:K)⟩

def frame (u v : Seed K) (w : K × K) : SL K :=
  ⟨![first u,second u v,last u v w],by
    rw [cross,pivot]
    unfold last
    dsimp only
    rw [div_mul_cancel₀ _ v.1.ne_zero]
    ring⟩

variable [Fintype K]

theorem many (K : Type) [Field K] [Fintype K] :
    Fintype.card (Seed K)^2 * Fintype.card K ^2 ≤ Fintype.card (SL K) := by
  let f : ((Seed K × Seed K) × (K × K)) → SL K := fun x => frame x.1.1 x.1.2 x.2
  have h : Function.Injective f := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,g⟩ t
    have q := congrArg Subtype.val t
    have r : a=d := first_inj (congrFun q 0)
    subst d
    have w : b=e := second_inj a (congrFun q 1)
    subst e
    have v : last a b c = last a b g := congrFun q 2
    have u : c=g := Prod.ext (congrArg Col.a v) (congrArg Col.u v)
    rw [u]
  simpa only [Fintype.card_prod,pow_two] using Fintype.card_le_of_injective f h

lemma seed_bound (K : Type) [Field K] [Fintype K] :
    Fintype.card K ^3 ≤ 2*Fintype.card (Seed K) := by
  have l : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [show Fintype.card (Seed K) = (Fintype.card K - 1)*(Fintype.card K)^2 by
    simp only [Seed,Fintype.card_prod,Fintype.card_units,pow_two],← mul_assoc,pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

end
end Heal.Split.Action

/-! ## Local -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

lemma single_bound (X : Frame K) (h : X 0 ≠ ⟨0,0,0⟩) :
    Fintype.card K ^3 ≤ 2*(orbit X).card := by
  have n (u : Seed K) : first u ≠ ⟨0,0,0⟩ := fun e => u.1.ne_zero (congrArg Col.a e)
  choose G a using fun u => send_single h (n u)
  let f : Seed K → ↥(orbit X) := fun u => ⟨act (G u).val X,(mem_orbit ..).mpr ⟨_,rfl⟩⟩
  have i : Function.Injective f := by
    intro u v e
    apply first_inj
    rw [← a u,← a v]
    exact congrFun (congrArg Subtype.val e) 0
  exact (seed_bound K).trans (Nat.mul_le_mul_left _
    ((Fintype.card_le_of_injective f i).trans_eq (Fintype.card_coe _)))

lemma double_bound (X : Frame K) (j : Fin 3) (h : ¬ parallel (X 0) (X j)) :
    Fintype.card K ^6 ≤ 4*(orbit X).card := by
  choose G a b using fun z : Seed K × Seed K => send_pair h (independent z.1 z.2)
  let f : Seed K × Seed K → ↥(orbit X) :=
    fun z => ⟨act (G z).val X,(mem_orbit ..).mpr ⟨_,rfl⟩⟩
  have i : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨s,t⟩ e
    have d := congrArg Subtype.val e
    have c : first u = first s := (a (u,v)).symm.trans ((congrFun d 0).trans (a (s,t)))
    have r : u=s := first_inj c
    subst s
    exact Prod.ext rfl (second_inj u ((b (u,v)).symm.trans ((congrFun d j).trans (b (u,t)))))
  have w := (Fintype.card_le_of_injective f i).trans_eq (Fintype.card_coe _)
  rw [Fintype.card_prod,← pow_two] at w
  rw [show 6=3*2 from rfl,pow_mul]
  exact (Nat.pow_le_pow_left (seed_bound K) 2).trans
    ((mul_pow _ _ _).le.trans (Nat.mul_le_mul_left _ w))

lemma triple_bound (X : Frame K) (h : det X ≠ 0) :
    Fintype.card K ^8 ≤ 4*(orbit X).card := by
  let f : SL K → ↥(orbit X) := fun g => ⟨act g.val X,(mem_orbit ..).mpr ⟨g,rfl⟩⟩
  have i : Function.Injective f := fun _ _ e => Subtype.ext (right_cancel _ h (congrArg Subtype.val e))
  have l := (many K).trans ((Fintype.card_le_of_injective f i).trans_eq (Fintype.card_coe _))
  calc
    _ = (Fintype.card K^3)^2*Fintype.card K^2 := by ring
    _ ≤ (2*Fintype.card (Seed K))^2 * Fintype.card K^2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (seed_bound K) _)
    _ = 4*(Fintype.card (Seed K)^2 * Fintype.card K^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ l

variable {p : ℕ}
def rankTwo (p : ℕ) (X : Frame ℤ) := if ((det X:ℤ):ZMod p) = 0 then p else 1
def localOrbit (p : ℕ) [NeZero p] (X : Frame ℤ) := orbit (fun i => cast p (X i))

theorem local_bound [hp : Fact p.Prime] (X : Frame ℤ) (n : cast p (X 0) ≠ ⟨0,0,0⟩) :
    p^8 ≤ 4 * rankWeight p X ^3 * rankTwo p X ^2 * (localOrbit p X).card := by
  let Y := fun i => cast p (X i)
  unfold rankWeight rankTwo
  rw [det_cast]
  by_cases a : OneRank Y
  · have d : det Y = 0 := a.1.det_zero (Y 2)
    rw [if_pos a,if_pos d]
    have b := single_bound Y n
    rw [ZMod.card] at b
    have l : p^3 ≤ 4*(localOrbit p X).card := b.trans (Nat.mul_le_mul_right _ (by decide))
    exact (show p^8=p^5*p^3 by ring).le.trans ((Nat.mul_le_mul_left _ l).trans_eq (by ring))
  rw [if_neg a]
  by_cases d : det Y = 0
  · rw [if_pos d]
    have j : ∃ j, ¬ parallel (Y 0) (Y j) := by
      by_contra! e
      exact a ⟨e 1,e 2⟩
    obtain ⟨i,u⟩ := j
    have b := double_bound Y i u
    rw [ZMod.card] at b
    exact (show p^8=p^2*p^6 by ring).le.trans ((Nat.mul_le_mul_left _ b).trans_eq
      (by unfold localOrbit Y;ring))
  rw [if_neg d,one_pow,one_pow,mul_one,mul_one]
  have b := triple_bound Y d
  rw [ZMod.card] at b
  exact b

end
end Heal.Split.Action

/-! ## Glue -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)
abbrev Place := Option Site
def place (j : Place) : ℕ := match j with
  | none => r
  | some k => s.P k
omit hr in
lemma at_zero : place s none = r := by simp [place]
omit hr in
lemma at_some (k : Site) : place s (some k) = s.P k := rfl
instance primePlace (j : Place) : Fact (place s j).Prime := by
  cases j with
  | none => rw [at_zero];exact hr
  | some k => exact ⟨s.prime k⟩

omit hr in
lemma place_prod : ∏ j, place s j = s.h := by
  rw [Fintype.prod_option,at_zero]
  rfl

lemma glue_num (v : ∀ j, ZMod (place s j)) : ∃ a : ℤ, ∀ j, (a:ZMod (place s j)) = v j := by
  obtain ⟨a,b,c⟩ := s.combine (v none) (fun j => v (some j))
  exact ⟨a,fun j => by cases j with
    | none => exact b
    | some k => exact c k⟩

lemma glue_mat (v : ∀ j, Frame (ZMod (place s j))) :
    ∃ G : Frame ℤ, ∀ j i, cast (place s j) (G i) = v j i := by
  choose a p using fun i => glue_num s (fun j => (v j i).a)
  choose b q using fun i => glue_num s (fun j => (v j i).u)
  choose c z using fun i => glue_num s (fun j => (v j i).v)
  exact ⟨fun i => ⟨a i,b i,c i⟩,fun j i => col_ext (p i j) (q i j) (z i j)⟩

lemma one_mod (G : Frame ℤ) (e : ∀ j, ((det G : ℤ):ZMod (place s j)) = 1) :
    ((det G:ℤ) : ZMod s.h) = 1 := by
  have q (j : Place) : (place s j:ℤ) ∣ 1 - det G :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (by rw [e j,Int.cast_one])
  have g := (s.hdvd (x:=1-det G)).mpr ⟨q none,fun j => q (some j)⟩
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr g).trans Int.cast_one

def Components (X : Frame ℤ) := (j : Place) → ↥(localOrbit (place s j) X)
instance partsFinite (X : Frame ℤ) : Fintype (Components s X) := by unfold Components;infer_instance

lemma glue_orbit (X : Frame ℤ) (Y : Components s X) :
    ∃ Z : Frame ℤ, s.Orbit X Z ∧ ∀ j i, cast (place s j) (Z i) = (Y j).val i := by
  choose G b using fun j => (mem_orbit ..).mp (Y j).property
  obtain ⟨H,e⟩ := glue_mat s (fun j => (G j).val)
  refine ⟨act H X,⟨H,one_mod s H ?_,fun _ => rfl⟩,?_⟩
  · intro j
    rw [det_cast]
    simp only [e,(G j).property]
  intro j i
  rw [act,shift_cast]
  simp only [e]
  exact congrFun (b j) i

end
end Heal.Split.Action

/-! ## Global -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)

omit hr in
lemma place_dvd (j : Place) : place s j ∣ s.h := by
  cases j with
  | none => exact dvd_mul_right ..
  | some k => exact s.local_dvd k

lemma multiply_orbits (X : Frame ℤ) :
    (∏ j, (localOrbit (place s j) X).card) ≤ (orbit (modFrame s.h X)).card := by
  choose Z a b using glue_orbit s X
  let f : Components s X → ↥(orbit (modFrame s.h X)) :=
    fun t => ⟨modFrame s.h (Z t),(orbit_iff s _ _).mpr (a t)⟩
  have u : Function.Injective f := by
    intro t w e
    have v : modFrame s.h (Z t) = modFrame s.h (Z w) := congrArg Subtype.val e
    funext j
    apply Subtype.ext
    funext i
    rw [← b t j i,← b w j i]
    exact descend (place_dvd s _) (congrFun v i)
  have g := Fintype.card_le_of_injective f u
  simpa only [Components,Fintype.card_pi,Fintype.card_coe] using g

def D₃ (X : Frame ℤ) := ∏ j, rankTwo (place s j) X

omit hr in
lemma D₂_prod (X : Frame ℤ) : s.D₂ X = ∏ j, rankWeight (place s j) X := by
  rw [Fintype.prod_option]
  rfl

theorem orbit_bound (X : Frame ℤ) (n : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩) :
    s.h^8 ≤ 4^8 * s.D₂ X ^3 * D₃ s X ^2 * (orbit (modFrame s.h X)).card := by
  have l := prod_le_prod' (s:=univ) (fun j _ => local_bound X (n j))
  rw [prod_pow,place_prod,prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,
    prod_pow,prod_pow,← D₂_prod] at l
  have c : Fintype.card Place = 8 := by simp [Place,Site]
  rw [c] at l
  exact l.trans (Nat.mul_le_mul_left _ (multiply_orbits s X))

lemma good_source (t : Code r) {X : Frame ℤ} {p : Row (Point (ZMod r))} {w : s.Noise}
    (f : s.Realizes t p w X) (u : nz (xs p)) (v : nz (ys p)) :
    ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩ := by
  intro j
  cases j with
  | none =>
    rw [at_zero,(f 0).1]
    exact fun e => A_ne 3 (u 0) (congrArg Col.a e)
  | some j =>
    rw [at_some,(f 0).2 j]
    apply s.ordinary_ne
    unfold coord
    split
    · exact v 0
    exact u 0

theorem source_bound (t : Code r) {p : Row (Point (ZMod r))} (w : s.Noise)
    (u : nz (xs p)) (v : nz (ys p)) :
    let X := s.matrix t p w
    s.h^8 ≤ 4^8 * s.D₂ X ^3 * D₃ s X ^2 * (orbit (modFrame s.h X)).card :=
  orbit_bound s _ (good_source s t (s.realizes t p w) u v)

end
end Heal.Split.Action

/-! ## Span -/

namespace Heal.Split.Action
open Finset
noncomputable section
variable {K : Type} [CommRing K]

def spanRows (X : Frame K) : AddSubgroup (Row K) where
  carrier := {y | ∃ q : Col K, ∀ i, dot q (X i) = y i}
  zero_mem' := ⟨⟨0,0,0⟩,by intro i;simp [dot]⟩
  add_mem' := by
    rintro _ _ ⟨p,a⟩ ⟨q,b⟩
    refine ⟨⟨p.a+q.a,p.u+q.u,p.v+q.v⟩,fun i => ?_⟩
    rw [Pi.add_apply,← a,← b]
    simp only [dot]
    ring
  neg_mem' := by
    rintro _ ⟨p,a⟩
    refine ⟨⟨-p.a,-p.u,-p.v⟩,fun i => ?_⟩
    rw [Pi.neg_apply,← a]
    simp only [dot]
    ring

lemma span_sub (X : Frame K) {v w : Row K} (u : v ∈ spanRows X) (b : w ∈ spanRows X) :
    v-w ∈ spanRows X := (spanRows X).sub_mem u b

def dual (x y z : Col K) (a b c : K) : Col K :=
  mult ![cross3 y z,cross3 z x,cross3 x y] ⟨a,b,c⟩

lemma dual_eq (x y z : Col K) (a b c : K) :
    dot (dual x y z a b c) x = a * det ![x,y,z] ∧
    dot (dual x y z a b c) y = b * det ![x,y,z] ∧
    dot (dual x y z a b c) z = c * det ![x,y,z] := by
  simp [dual,dot,mult,cross3,det,alt]
  constructor
  · ring
  constructor <;> ring

lemma plane_eq (x y z w q : Col K) :
    dot q w * det ![x,y,z] = dot q x * det ![w,y,z] +
      dot q y * det ![x,w,z] + dot q z * det ![x,y,w] := by
  simp [dot,det,alt]
  ring

end
end Heal.Split.Action

namespace Heal.Split.Action
variable {K : Type} [Field K]
lemma line_zero {x y q : Col K} (h : x ≠ ⟨0,0,0⟩) (e : parallel x y) (v : dot q x = 0) :
    dot q y = 0 := by
  unfold dot at v ⊢
  obtain ⟨⟨a,b⟩,c⟩ := e
  by_cases u : x.a = 0
  · by_cases t : x.u = 0
    · have z : x.v ≠ 0 := fun g => h (col_ext u t g)
      apply (mul_eq_zero.mp (show x.v*_ = 0 from ?_)).resolve_left z
      linear_combination y.v*v - q.a*b - q.u*c
    apply (mul_eq_zero.mp (show x.u*_ = 0 from ?_)).resolve_left t
    linear_combination y.u*v - q.a*a + q.v*c
  apply (mul_eq_zero.mp (show x.a*_ = 0 from ?_)).resolve_left u
  linear_combination y.a*v + q.u*a + q.v*b

lemma plane_zero {x y w q : Col K} (e : ¬ parallel x y) (v : dot q x=0) (u : dot q y=0)
    (l : det ![x,y,w] = 0) : dot q w = 0 := by
  obtain ⟨z,g⟩ := finish_pair e
  simpa only [g,v,u,l,mul_one,zero_mul,mul_zero,add_zero] using plane_eq x y z w q

lemma interpolate {x y z : Col K} (u : det ![x,y,z] ≠ 0) (a b c : K) :
    ∃ q : Col K, dot q x=a ∧ dot q y=b ∧ dot q z=c := by
  obtain ⟨e,f,g⟩ := dual_eq x y z (a/det ![x,y,z]) (b/det ![x,y,z]) (c/det ![x,y,z])
  exact ⟨_,e.trans (div_mul_cancel₀ _ u),f.trans (div_mul_cancel₀ _ u),g.trans (div_mul_cancel₀ _ u)⟩

end Heal.Split.Action

/-! ## Reps -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K]
structure Reps (X : Frame K) (T : Finset (Row K)) : Prop where
  unique : ∀ x ∈ T, ∀ y ∈ T, x-y ∈ spanRows X → x=y
  cover : ∀ x : Row K, ∃ y ∈ T, x-y ∈ spanRows X

omit [Fintype K] in
lemma eval_mem (X : Frame K) (q : Col K) : (fun i => dot q (X i)) ∈ spanRows X :=
  ⟨q,fun _ => rfl⟩

omit [Fintype K] in
lemma repr_full (X : Frame K) (g : det X ≠ 0) :
    ∃ T, Reps X T ∧ T.card = 1 := by
  refine ⟨{0},⟨fun x a y b _ => (mem_singleton.mp a).trans (mem_singleton.mp b).symm,?_⟩,
    card_singleton _⟩
  intro x
  obtain ⟨q,u,v,w⟩ := interpolate (x:=X 0) (y:=X 1) (z:=X 2) g (x 0) (x 1) (x 2)
  refine ⟨0,mem_singleton_self _,?_⟩
  rw [sub_zero]
  refine ⟨q,fun i => ?_⟩
  rcases cases3 i with rfl|rfl|rfl
  · exact u
  · exact v
  exact w

lemma repr_single (X : Frame K) (g : X 0 ≠ ⟨0,0,0⟩)
    (v : parallel (X 0) (X 1)) (w : parallel (X 0) (X 2)) :
    ∃ T, Reps X T ∧ T.card = Fintype.card K ^2 := by
  let f : K × K → Row K := fun z => ![0,z.1,z.2]
  have l : Function.Injective f := fun _ _ e => Prod.ext (congrFun e 1) (congrFun e 2)
  refine ⟨univ.image f,⟨?_,?_⟩,by rw [card_image_of_injective _ l,card_univ,Fintype.card_prod,pow_two]⟩
  · intro x a y b e
    obtain ⟨s,_,rfl⟩ := mem_image.mp a
    obtain ⟨t,_,rfl⟩ := mem_image.mp b
    obtain ⟨q,h⟩ := e
    have u : dot q (X 0) = 0 := (h 0).trans (sub_self _)
    apply congrArg f
    exact Prod.ext (sub_eq_zero.mp ((h 1).symm.trans (line_zero g v u)))
      (sub_eq_zero.mp ((h 2).symm.trans (line_zero g w u)))
  intro x
  obtain ⟨y,u⟩ := first_pair g
  obtain ⟨z,d⟩ := finish_pair u
  obtain ⟨q,e,_,_⟩ := interpolate (by rw [d];exact one_ne_zero : det ![X 0,y,z] ≠ 0) (x 0) 0 0
  let j : Row K := fun i => dot q (X i)
  refine ⟨x-j,mem_image.mpr ⟨((x-j) 1,(x-j) 2),mem_univ _,?_⟩,by
    rw [sub_sub_cancel]; exact eval_mem _ _⟩
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · exact (sub_eq_zero.mpr e.symm).symm
  · rfl
  rfl

lemma repr_pair (X : Frame K) (g : det X = 0) (j k : Fin 3)
    (p : (j=1 ∧ k=2) ∨ (j=2 ∧ k=1)) (u : ¬ parallel (X 0) (X j)) :
    ∃ T, Reps X T ∧ T.card = Fintype.card K := by
  let f : K → Row K := fun z i => if i=k then z else 0
  have l : Function.Injective f := fun _ _ e => by simpa [f] using congrFun e k
  have c : det ![X 0,X j,X k]=0 := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g
    have b : det ![X 0,X 2,X 1] = -det X := by simp [det,alt];ring
    rw [b,g,neg_zero]
  have d : j ≠ k ∧ (0:Fin 3) ≠ k := by rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  refine ⟨univ.image f,⟨?_,?_⟩,by rw [card_image_of_injective _ l,card_univ]⟩
  · intro x a y b e
    obtain ⟨s,_,rfl⟩ := mem_image.mp a
    obtain ⟨t,_,rfl⟩ := mem_image.mp b
    obtain ⟨q,h⟩ := e
    have t0 : dot q (X 0) = 0 := by simpa [f,d.2] using h 0
    have tj : dot q (X j) = 0 := by simpa [f,d.1] using h j
    apply congrArg f
    simpa [f,sub_eq_zero] using (h k).symm.trans (plane_zero u t0 tj c)
  intro x
  obtain ⟨z,b⟩ := finish_pair u
  obtain ⟨q,e,h,_⟩ := interpolate (by rw [b];exact one_ne_zero : det ![X 0,X j,z] ≠ 0) (x 0) (x j) 0
  let a : Row K := fun i => dot q (X i)
  refine ⟨x-a,mem_image.mpr ⟨(x-a) k,mem_univ _,?_⟩,by
    rw [sub_sub_cancel];exact eval_mem _ _⟩
  funext i
  have v : i=0 ∨ i=j ∨ i=k := by rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  rcases v with rfl|rfl|rfl
  · simp [f,d.2,a,e]
  · simp [f,d.1,a,h]
  simp [f]

end
end Heal.Split.Action

/-! ## Lat -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section

def red (p : ℕ) : Row ℤ →+ Row (ZMod p) where
  toFun x i := x i
  map_zero' := by funext i;simp
  map_add' x y := by funext i;simp

lemma red_iff (p : ℕ) (x : Row ℤ) (X : Frame ℤ) :
    red p x ∈ spanRows (modFrame p X) ↔
      ∃ q : Col (ZMod p), ∀ i, dot q (cast p (X i)) = (x i:ZMod p) := Iff.rfl

lemma dot_cast (p : ℕ) (q z : Col ℤ) :
    ((dot q z:ℤ):ZMod p) = dot (cast p q) (cast p z) := by
  simp [dot,cast]

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)
def lattice (X : Frame ℤ) := (spanRows (modFrame s.h X)).comap (red s.h)

omit hr in
lemma sublattice (X : Frame ℤ) (v : Row ℤ) : (s.h:ℤ) • v ∈ lattice s X := by
  change red s.h _ ∈ spanRows _
  have u : red s.h ((s.h:ℤ) • v) = 0 := by
    funext i
    simp [red,ZMod.natCast_self]
  rw [u]
  exact AddSubgroup.zero_mem _

lemma in_lattice (X : Frame ℤ) (x : Row ℤ) :
    x ∈ lattice s X ↔ ∀ j, red (place s j) x ∈ spanRows (modFrame (place s j) X) := by
  change red s.h x ∈ spanRows _ ↔ _
  simp only [red_iff]
  constructor
  · rintro ⟨q,h⟩ j
    let v : Col ℤ := ⟨q.a.val,q.u.val,q.v.val⟩
    have g : cast s.h v=q := by simp [v,cast]
    refine ⟨cast (place s j) v,fun i => ?_⟩
    rw [← dot_cast,ZMod.intCast_eq_intCast_iff_dvd_sub]
    apply dvd_trans (show (place s j:ℤ) ∣ (s.h:ℤ) by exact_mod_cast place_dvd s j)
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,dot_cast,g,h]
  intro y
  choose q h using y
  obtain ⟨G,t⟩ := glue_mat s (fun j _ => q j)
  refine ⟨cast s.h (G 0),fun i => ?_⟩
  rw [← dot_cast,ZMod.intCast_eq_intCast_iff_dvd_sub]
  have l (j : Place) : (place s j:ℤ) ∣ x i-dot (G 0) (X i) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,dot_cast,t,h]
  exact s.hdvd.mpr ⟨l none,fun j => l (some j)⟩

lemma glue_row (v : ∀ j, Row (ZMod (place s j))) :
    ∃ x : Row ℤ, ∀ j, red (place s j) x = v j := by
  choose x h using fun i => glue_num s (fun j => v j i)
  exact ⟨x,fun j => funext fun i => h i j⟩

omit hr in
lemma lattice_rows (X Y : Frame ℤ) (a : s.Orbit X Y) :
    (fun i => (Y i).a) ∈ lattice s X ∧ (fun i => (Y i).u) ∈ lattice s X ∧
      (fun i => (Y i).v) ∈ lattice s X := by
  obtain ⟨G,_,v⟩ := a
  have e (i : Fin 3) := (v i).trans (shift_cast _ _ _)
  exact ⟨⟨⟨(G 0).a,(G 1).a,(G 2).a⟩,fun i => congrArg Col.a (e i).symm⟩,
    ⟨⟨(G 0).u,(G 1).u,(G 2).u⟩,fun i => congrArg Col.u (e i).symm⟩,
    ⟨⟨(G 0).v,(G 1).v,(G 2).v⟩,fun i => congrArg Col.v (e i).symm⟩⟩

end
end Heal.Split.Action

/-! ## Index -/

namespace Heal.Split.Action
open Finset
open scoped Classical
noncomputable section

lemma representatives {p : ℕ} [Fact p.Prime] (X : Frame ℤ) (e : cast p (X 0) ≠ ⟨0,0,0⟩) :
    ∃ T, Reps (modFrame p X) T ∧ T.card = rankWeight p X * rankTwo p X := by
  let Y := fun i => cast p (X i)
  unfold rankWeight rankTwo
  rw [det_cast]
  by_cases a : OneRank Y
  · have d : det Y = 0 := a.1.det_zero (Y 2)
    rw [if_pos a,if_pos d]
    simpa only [ZMod.card,pow_two] using repr_single Y e a.1 a.2
  rw [if_neg a,one_mul]
  by_cases u : det Y=0
  · rw [if_pos u]
    by_cases v : parallel (Y 0) (Y 1)
    · have w : ¬ parallel (Y 0) (Y 2) := fun g => a ⟨v,g⟩
      simpa only [ZMod.card] using repr_pair Y u 2 1 (by decide) w
    simpa only [ZMod.card] using repr_pair Y u 1 2 (by decide) v
  rw [if_neg u]
  exact repr_full Y u

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)

theorem lattice_index (X : Frame ℤ) (e : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩) :
    (lattice s X).index = s.D₂ X * D₃ s X := by
  choose T q g using fun j => representatives X (e j)
  let U := (j : Place) → ↥(T j)
  choose f v using fun x : U => glue_row s (fun j => (x j).val)
  let F := fun x : U => (QuotientAddGroup.mk (f x) : Row ℤ ⧸ lattice s X)
  have i : Function.Injective F := by
    intro x y eq
    have a : f x - f y ∈ lattice s X := QuotientAddGroup.eq_iff_sub_mem.mp eq
    funext j
    apply Subtype.ext
    apply (q j).unique _ (x j).property _ (y j).property
    have l := (in_lattice s _ _).mp a j
    rw [map_sub,v,v] at l
    exact l
  have u : Function.Surjective F := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
    choose z m t using fun j => (q j).cover (red (place s j) x)
    let w : U := fun j => ⟨z j,m j⟩
    refine ⟨w,Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr ?_)⟩
    apply (in_lattice s X _).mpr
    intro j
    rw [map_sub,v]
    exact t j
  have b : Nat.card U = ∏ j, (T j).card := by
    rw [Nat.card_eq_fintype_card]
    simp only [U,Fintype.card_pi,Fintype.card_coe]
  rw [AddSubgroup.index_eq_card,← Nat.card_congr (Equiv.ofBijective F ⟨i,u⟩),b]
  simp only [g,prod_mul_distrib,D₂_prod,D₃]

theorem equation18 (t : Code r) {p : Row (Point (ZMod r))} (w : s.Noise)
    (u : nz (xs p)) (v : nz (ys p)) :
    let X := s.matrix t p w
    (lattice s X).index = s.D₂ X * D₃ s X ∧
      (∀ z : Row ℤ, (s.h:ℤ) • z ∈ lattice s X) ∧
      s.h^8 ≤ 4^8 * s.D₂ X ^3 * D₃ s X ^2 * (orbit (modFrame s.h X)).card :=
  ⟨lattice_index s _ (good_source s t (s.realizes t p w) u v),
    sublattice s _,source_bound s t w u v⟩

end
end Heal.Split.Action

/-! ## Project -/

namespace Heal.Split
namespace Project
noncomputable section

def Box (N : ℕ) (x : Col ℤ) := Prim x ∧ 0 ≤ x.a ∧ x.a < N ∧
  0 ≤ x.u ∧ x.u < N ∧ (N:ℤ) ≤ x.v ∧ x.v < 2*N

def point (x : Col ℤ) : Point ℝ := ((x.a:ℝ)/x.v, (x.u:ℝ)/x.v)
def inside (p : Point ℝ) := 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1

variable {N : ℕ} {x y : Col ℤ}
lemma Box.pos (b : Box N x) : 0 < x.v := by unfold Box at b;omega
lemma Box.positive (b : Box N x) : Positive x := ⟨b.2.1,b.2.2.2.1,b.pos.le⟩

lemma Box.inside (b : Box N x) : inside (point x) := by
  have n : 0 < (x.v:ℝ) := by exact_mod_cast b.pos
  unfold Box at b
  refine ⟨div_nonneg (by exact_mod_cast b.2.1) n.le,(div_lt_one n).mpr ?_,
    div_nonneg (by exact_mod_cast b.2.2.2.1) n.le,(div_lt_one n).mpr ?_⟩
  · exact_mod_cast (by omega : x.a<x.v)
  exact_mod_cast (by omega : x.u<x.v)

lemma point_inj (a : Box N x) (b : Box N y) (e : point x = point y) : x=y := by
  have p : (x.v:ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
  have q : (y.v:ℝ) ≠ 0 := by exact_mod_cast b.pos.ne'
  simp only [point,Prod.mk.injEq,div_eq_div_iff p q] at e
  have h : x.a*y.v = y.a*x.v := by exact_mod_cast e.1
  have g : x.u*y.v = y.u*x.v := by exact_mod_cast e.2
  apply a.1.eq_of_parallel b.1 a.positive b.positive
  refine ⟨⟨?_,sub_eq_zero.mpr h⟩,sub_eq_zero.mpr g⟩
  apply (mul_eq_zero.mp (show x.v*_ = 0 from ?_)).resolve_left a.pos.ne'
  linear_combination x.u*h - x.a*g

def twice (p : Row (Point ℝ)) :=
  ((p 1).1-(p 0).1)*((p 2).2-(p 0).2) - ((p 1).2-(p 0).2)*((p 2).1-(p 0).1)
def area (p : Row (Point ℝ)) := |twice p| / 2
def denominator (X : Row (Col ℤ)) : ℝ := ((X 0).v:ℝ) * (X 1).v * (X 2).v

lemma projected (X : Row (Col ℤ)) (b : ∀ i, Box N (X i)) :
    twice (point ∘ X) = (det X:ℤ)/denominator X := by
  have n (i : Fin 3) : ((X i).v:ℝ) ≠ 0 := by exact_mod_cast (b i).pos.ne'
  simp only [twice,Function.comp_apply,point,det,alt,denominator]
  push_cast
  field_simp [n]
  ring

lemma positive_den (X : Row (Col ℤ)) (b : ∀ i, Box N (X i)) :
    0 < denominator X ∧ denominator X ≤ 8*(N:ℝ)^3 := by
  have l (i : Fin 3) : 0 < ((X i).v:ℝ) := by exact_mod_cast (b i).pos
  have u (i : Fin 3) : ((X i).v:ℝ) ≤ 2*N := by exact_mod_cast (b i).2.2.2.2.2.2.le
  unfold denominator
  have k := l 0
  have m := l 1
  have g := l 2
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul (mul_le_mul (u 0) (u 1) m.le (by positivity)) (u 2) g.le
    (by positivity)).trans_eq (by ring)

theorem lower {τ : ℕ} (X : Row (Col ℤ)) (b : ∀ i, Box N (X i)) (h : (τ:ℤ) ≤ |det X|) :
    (τ:ℝ)/(16*N^3) ≤ area (point ∘ X) := by
  obtain ⟨d,g⟩ := positive_den X b
  rw [area,projected X b,abs_div,abs_of_pos d,div_div]
  have u : (τ:ℝ) ≤ |((det X:ℤ):ℝ)| := by exact_mod_cast h
  exact div_le_div₀ (abs_nonneg _) u (by positivity) (by linarith)

end
end Project
end Heal.Split

/-! ## Power -/

namespace Heal.Split.Project
noncomputable section

def pop (r m F : ℕ) := r^70*F*m^2
def boxSide (r m F : ℕ) := ⌊(r:ℝ)^52*F*(m:ℝ)^(4/3:ℝ)⌋₊

variable {r m : ℕ} {s : Params r}

lemma cube_bound (r m F : ℕ) : boxSide r m F ^3 ≤ r^156*F^3*m^4 := by
  have b := Nat.floor_le (show 0 ≤ (r:ℝ)^52*F*(m:ℝ)^(4/3:ℝ) by positivity)
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ) ≤ (boxSide r m F:ℝ)) b 3
  rw [mul_pow,mul_pow,← pow_mul,← Real.rpow_mul_natCast (Nat.cast_nonneg m),
    show (4/3:ℝ)*(↑(3:ℕ):ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast] at h
  exact_mod_cast h

lemma window_lower (u : Uniform s m) : r^17*s.F ≤ s.L/2 := by
  have b := u.modulus.1
  rw [Params.h] at b
  have w := s.large
  have d : 2*(r^17*s.F) ≤ s.L := by
    apply le_of_mul_le_mul_left _ (by omega : 0<r)
    apply le_trans _ b
    rw [u.volume]
    calc
      _ = 2*r*(r*m)^17 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  exact (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by rwa [mul_comm])

lemma population (u : Uniform s m) :
    pop r m s.F ^17 = r^1190 * s.F^19 := by
  rw [pop,u.volume]
  ring

set_option maxRecDepth 4096 in
lemma log_powers (u : Uniform s (width r)) :
    (r:ℝ)^1494 * (Real.log r)^19 ≤ (pop r (width r) s.F:ℝ)^17 ∧
      (pop r (width r) s.F:ℝ)^17 ≤ (2:ℝ)^323 * r^1494 * (Real.log r)^19 := by
  obtain ⟨_,_,a,b⟩ := width_bounds s.large
  have c : 0 ≤ (r:ℝ)^16 * Real.log r :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ r by have := s.large;omega)))
  have d : (pop r (width r) s.F:ℝ)^17 = (r:ℝ)^1190 * ((width r:ℝ)^17)^19 := by
    exact_mod_cast (population u).trans (congrArg (fun f => r^1190*f^19) u.volume)
  rw [d]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c a 19) (pow_nonneg (Nat.cast_nonneg r) 1190))
    exact le_of_eq (by ring)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 19) (pow_nonneg (Nat.cast_nonneg r) 1190))
  exact le_of_eq (by ring)

theorem projected_scale (u : Uniform s m) (X : Row (Col ℤ))
    (g : ∀ i, Box (boxSide r m s.F) (X i)) (e : (↑(s.L/2:ℕ):ℤ) ≤ |det X|) :
    (r:ℝ)/(16*(pop r m s.F:ℝ)^2) ≤ area (point ∘ X) := by
  have n : 0 < boxSide r m s.F := by
    have h := g 0
    unfold Box at h
    omega
  have l := s.large
  have p : 0 < pop r m s.F := by
    have d := u.pos
    rw [pop,u.volume]
    positivity
  have t : r*boxSide r m s.F^3 ≤ s.L/2 * (pop r m s.F)^2 := by
    apply (Nat.mul_le_mul_left r (cube_bound r m s.F)).trans
    apply le_trans _ (Nat.mul_le_mul_right _ (window_lower u))
    unfold pop
    exact le_of_eq (by ring)
  apply le_trans _ (lower X g e)
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_left_comm,mul_left_comm (↑(s.L/2:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast t) (by positivity)

end
end Heal.Split.Project

/-! ## Height -/

namespace Heal.Split.Count
open Action Finset
abbrev V := Col ℤ

def diff (x y : V) : V := ⟨x.a-y.a,x.u-y.u,x.v-y.v⟩
def ht (x : V) := max x.a.natAbs (max x.u.natAbs x.v.natAbs)
def zero : V := ⟨0,0,0⟩

lemma ht_le {x : V} {R : ℕ} : ht x ≤ R ↔
    x.a.natAbs ≤ R ∧ x.u.natAbs ≤ R ∧ x.v.natAbs ≤ R := by
  simp [ht]

lemma ht_zero {x : V} : ht x = 0 ↔ x=zero := by
  cases x
  simp [ht,zero]

lemma ht_pos {x : V} : 0 < ht x ↔ x≠zero := Nat.pos_iff_ne_zero.trans (not_congr ht_zero)

lemma diff_eq {x y : V} : diff x y=zero ↔ x=y := by
  cases x; cases y
  simp [diff,zero,sub_eq_zero]

lemma ht_diff {x y : V} {R : ℕ} (a : ht x ≤ R) (b : ht y ≤ R) : ht (diff x y) ≤ 2*R := by
  rw [ht_le] at a b ⊢
  simp only [diff]
  omega

lemma ht_scale (k : ℤ) (x : V) : ht (scaleCol k x) = k.natAbs * ht x := by
  have h : Monotone (fun n : ℕ => k.natAbs * n) := fun _ _ e => Nat.mul_le_mul_left _ e
  simp only [ht,scaleCol,Int.natAbs_mul,h.map_max]

lemma ht_cross (x y : V) : ht (cross3 x y) ≤ 2 * ht x * ht y := by
  have l {a b c d : ℤ} (u : a.natAbs ≤ ht x) (v : c.natAbs ≤ ht x)
      (s : b.natAbs ≤ ht y) (t : d.natAbs ≤ ht y) :
      (a*b-c*d).natAbs ≤ 2*ht x*ht y := by
    have i : (a*b).natAbs ≤ ht x*ht y := by rw [Int.natAbs_mul];exact Nat.mul_le_mul u s
    have j : (c*d).natAbs ≤ ht x*ht y := by rw [Int.natAbs_mul];exact Nat.mul_le_mul v t
    rw [mul_assoc]
    omega
  obtain ⟨a,b,c⟩ := ht_le.mp (le_refl (ht x))
  obtain ⟨d,e,f⟩ := ht_le.mp (le_refl (ht y))
  unfold cross3
  rw [ht_le]
  dsimp only
  rw [mul_comm y.u x.v,mul_comm y.a x.v,mul_comm y.a x.u]
  exact ⟨l b c f e,l c a d f,l a b e d⟩

lemma zero_cross {x y : V} : cross3 x y = zero ↔ parallel x y := by
  simp only [cross3,zero,Col.mk.injEq,parallel,dep,sub_eq_zero]
  exact ⟨fun h => ⟨⟨h.2.2,h.2.1.symm⟩,h.1⟩,fun h => ⟨h.2,h.1.2.symm,h.1.1⟩⟩

lemma flip {x y : V} (e : parallel x y) : parallel y x := by
  simp only [parallel,dep,sub_eq_zero] at e ⊢
  exact ⟨⟨e.1.1.symm,e.1.2.symm⟩,e.2.symm⟩

lemma prod_eq {x y : V} (e : parallel x y) :
    scaleCol x.a y = scaleCol y.a x ∧ scaleCol x.u y = scaleCol y.u x ∧
    scaleCol x.v y = scaleCol y.v x := by
  obtain ⟨⟨p,q⟩,r⟩ := e
  simp only [scaleCol,Col.mk.injEq]
  constructor
  · exact ⟨mul_comm ..,sub_eq_zero.mp p,sub_eq_zero.mp q⟩
  constructor
  · exact ⟨by linear_combination -p,mul_comm ..,sub_eq_zero.mp r⟩
  exact ⟨by linear_combination -q,by linear_combination -r,mul_comm ..⟩

lemma parallel_size {x y : V} (e : parallel x y) :
    x.a.natAbs * ht y = y.a.natAbs * ht x ∧
    x.u.natAbs * ht y = y.u.natAbs * ht x ∧
    x.v.natAbs * ht y = y.v.natAbs * ht x := by
  obtain ⟨a,b,c⟩ := prod_eq e
  simp only [← ht_scale,a,b,c,and_self]

lemma along (x : V) (h : x ≠ zero) :
    ∃ f : V → ℤ, (∀ v, (f v).natAbs ≤ ht v) ∧
      (∀ u v, f (diff u v) = f u-f v) ∧ (∀ y, parallel x y → (f y).natAbs = ht y) := by
  have p := ht_pos.mpr h
  have g : x.a.natAbs=ht x ∨ x.u.natAbs=ht x ∨ x.v.natAbs=ht x := by unfold ht;omega
  rcases g with a|a|a
  · refine ⟨Col.a,fun v => (ht_le.mp (le_refl (ht v))).1,fun _ _ => rfl,fun y e => ?_⟩
    exact Nat.eq_of_mul_eq_mul_right p ((parallel_size e).1.symm.trans (by rw [a,mul_comm]))
  · refine ⟨Col.u,fun v => (ht_le.mp (le_refl (ht v))).2.1,fun _ _ => rfl,fun y e => ?_⟩
    exact Nat.eq_of_mul_eq_mul_right p ((parallel_size e).2.1.symm.trans (by rw [a,mul_comm]))
  refine ⟨Col.v,fun v => (ht_le.mp (le_refl (ht v))).2.2,fun _ _ => rfl,fun y e => ?_⟩
  exact Nat.eq_of_mul_eq_mul_right p ((parallel_size e).2.2.symm.trans (by rw [a,mul_comm]))

end Heal.Split.Count

/-! ## Pack -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

lemma separated {α : Type} (S : Finset α) (f : α → ℤ) {R d : ℕ}
    (b : ∀ x ∈ S, (f x).natAbs ≤ R)
    (q : ∀ x ∈ S, ∀ y ∈ S, x≠y → d ≤ (f x-f y).natAbs) :
    S.card * d ≤ 2*R+d := by
  let g : ↥S × Fin d → Fin (2*R+d) := fun z =>
    ⟨(f z.1.val+(R:ℤ)+z.2.val).toNat,by have := b _ z.1.property;omega⟩
  have i : Function.Injective g := by
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    have h : (f x.val + (R:ℤ) + u.val).toNat = (f y.val + (R:ℤ) + v.val).toNat := congrArg Fin.val e
    have a := b _ x.property
    have c := b _ y.property
    have s : x.val=y.val := by
      by_contra t
      have := q _ x.property _ y.property t
      omega
    have k := Subtype.ext s
    subst y
    have d : u.val = v.val := by omega
    exact Prod.ext rfl (Fin.ext d)
  simpa using Fintype.card_le_of_injective g i

theorem line {S : Finset V} {R d : ℕ} {z : V} (h : z ≠ zero)
    (b : ∀ x ∈ S, ht x ≤ R)
    (p : ∀ x ∈ S, ∀ y ∈ S, parallel z (diff x y))
    (q : ∀ x ∈ S, ∀ y ∈ S, x≠y → d ≤ ht (diff x y)) :
    S.card*d ≤ 2*R+d := by
  obtain ⟨f,a,c,e⟩ := along z h
  refine separated S f (fun x u => (a x).trans (b x u)) ?_
  intro x u y v t
  rw [← c,e _ (p _ u _ v)]
  exact q _ u _ v t

lemma sum_over {α β : Type} [DecidableEq β] (T : Finset α) (f : α → β) (g : α → ℕ) :
    ∑ x ∈ T, g x = ∑ y ∈ T.image f, ∑ x ∈ T.filter (fun x => f x = y), g x := by
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x h => by simp [mem_image_of_mem f h]

lemma slices {α β : Type} [DecidableEq β] (T : Finset α) (f : α → β) {A B : ℕ}
    (h : ∀ y ∈ T.image f, (T.filter fun x => f x = y).card * A ≤ B) :
    T.card * A ≤ (T.image f).card * B := by
  have g := sum_le_sum h
  have v := sum_over T f (fun _ => A)
  simp only [sum_const,smul_eq_mul] at v g
  exact v.le.trans g

lemma normal {a d w : V} (u : dot w a=0) (v : dot w d=0) :
    parallel w (cross3 a d) := by
  unfold dot at u v
  simp only [parallel,dep,cross3]
  refine ⟨⟨?_,?_⟩,?_⟩
  · linear_combination a.v*v - d.v*u
  · linear_combination d.u*u - a.u*v
  linear_combination a.a*v - d.a*u

lemma cross_sub (a x y : V) : diff (cross3 a x) (cross3 a y) = cross3 a (diff x y) := by
  apply col_ext <;> simp only [cross3,diff] <;> ring

lemma dot_sub (w x y : V) : dot w (diff x y) = dot w x - dot w y := by
  simp only [dot,diff]
  ring

end
end Heal.Split.Count

/-! ## Plane -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical

lemma through {a x y : V} (g : a ≠ zero) (h : parallel a x) (l : parallel a y) : parallel x y := by
  have v : ∃ k p q : ℤ, k ≠ 0 ∧ scaleCol k x = scaleCol p a ∧ scaleCol k y = scaleCol q a := by
    by_cases t : a.a=0
    · by_cases b : a.u=0
      · exact ⟨a.v,_,_,fun e => g (col_ext t b e),(prod_eq h).2.2,(prod_eq l).2.2⟩
      exact ⟨_,_,_,b,(prod_eq h).2.1,(prod_eq l).2.1⟩
    exact ⟨_,_,_,t,(prod_eq h).1,(prod_eq l).1⟩
  obtain ⟨k,p,q,b,c,d⟩ := v
  have t : scaleCol (k^2) (cross3 x y) = cross3 (scaleCol k x) (scaleCol k y) := by
    apply col_ext <;> simp only [cross3,scaleCol] <;> ring
  rw [c,d] at t
  have n : cross3 (scaleCol p a) (scaleCol q a) = zero := by
    apply col_ext <;> simp only [cross3,scaleCol,zero] <;> ring
  rw [n] at t
  apply zero_cross.mp
  rw [← ht_zero]
  have w := ht_zero.mpr t
  rw [ht_scale] at w
  exact (Nat.mul_eq_zero.mp w).resolve_left (by simp [b])

/-- The area hypothesis is in the max norm of the cross product.
The direction set can be any collection containing all pair differences and the witnesses. -/
theorem plane {S : Finset V} {w : V} (g : w ≠ zero) {R D : ℕ}
    (b : ∀ x ∈ S, ht x ≤ R) (Γ : V → Prop)
    (u : ∀ x ∈ S, ∀ y ∈ S, Γ (diff x y))
    (p : ∀ a, Γ a → dot w a = 0)
    (e : ∀ a, Γ a → ∀ d, Γ d → ¬ parallel a d → D ≤ ht (cross3 a d))
    {x y : V} (c : Γ x) (d : Γ y) (l : ht x ≤ R) (m : ht y ≤ R)
    (t : ¬ parallel x y) : S.card * D ≤ 18*R^2 := by
  classical
  have nz : x ≠ zero := fun q => t (by rw [q];simp [parallel,dep,zero])
  have v : ∃ n : ℕ, ∃ a, Γ a ∧ a ≠ zero ∧ ht a=n := ⟨_,x,c,nz,rfl⟩
  obtain ⟨a,i,k,h⟩ := Nat.find_spec v
  have mini (z : V) (q : Γ z) (j : z ≠ zero) : ht a ≤ ht z := by
    rw [h]
    exact Nat.find_min' v ⟨z,q,j,rfl⟩
  have al := (mini x c nz).trans l
  have limit : D ≤ 2*ht a*R := by
    by_cases f : parallel a x
    · have z : ¬parallel a y := fun r => t (through k f r)
      exact (e _ i _ d z).trans ((ht_cross a y).trans (Nat.mul_le_mul_left _ m))
    exact (e _ i _ c f).trans ((ht_cross a x).trans (Nat.mul_le_mul_left _ l))
  let T := S.image (cross3 a)
  have image_bound : T.card*D ≤ 6*ht a*R := by
    apply le_trans _ (show 2*(2*ht a*R)+D ≤ 6*ht a*R by nlinarith)
    apply line g
    · intro f n
      obtain ⟨z,o,rfl⟩ := mem_image.mp n
      exact (ht_cross _ _).trans (Nat.mul_le_mul_left _ (b z o))
    · intro f n r j
      obtain ⟨z,o,rfl⟩ := mem_image.mp n
      obtain ⟨s,hs,rfl⟩ := mem_image.mp j
      rw [cross_sub]
      exact normal (p _ i) (p _ (u _ o _ hs))
    intro f n r j ne
    obtain ⟨z,o,rfl⟩ := mem_image.mp n
    obtain ⟨s,hs,rfl⟩ := mem_image.mp j
    rw [cross_sub]
    exact e _ i _ (u _ o _ hs) fun f => ne (diff_eq.mp ((cross_sub ..).trans (zero_cross.mpr f)))
  have fiber : S.card*ht a ≤ T.card*(3*R) := by
    apply slices
    intro z _
    apply le_trans _ (show 2*R+ht a ≤ 3*R by omega)
    apply line k
    · exact fun j r => b j (mem_filter.mp r).1
    · intro y r s q
      rw [← zero_cross,← cross_sub,diff_eq]
      exact (mem_filter.mp r).2.trans (mem_filter.mp q).2.symm
    intro j r s q ne
    exact mini _ (u _ (mem_filter.mp r).1 _ (mem_filter.mp q).1) (mt diff_eq.mp ne)
  apply le_of_mul_le_mul_right _ (ht_pos.mpr k)
  calc
    _ = S.card*ht a*D := by ring
    _ ≤ T.card*(3*R)*D := Nat.mul_le_mul_right _ fiber
    _ = T.card*D*(3*R) := by ring
    _ ≤ 6*ht a*R*(3*R) := Nat.mul_le_mul_right _ image_bound
    _ = _ := by ring

end Heal.Split.Count

/-! ## Prim -/

namespace Heal.Split.Count
open Action Finset
lemma nonzero {x : V} (p : Prim x) : x ≠ zero := by
  rintro rfl
  obtain ⟨a,b,c,e⟩ := p
  simp [zero] at e

lemma multiple {x y : V} (p : Prim x) (e : parallel x y) :
    ∃ n : ℤ, y = scaleCol n x := by
  obtain ⟨n,a,b,c⟩ := p.factor e
  exact ⟨n,col_ext a b c⟩

lemma below {x y : V} (p : Prim x) (e : parallel x y) (u : y≠zero) :
    ht x ≤ ht y := by
  obtain ⟨n,rfl⟩ := multiple p e
  have l := ht_pos.mpr u
  rw [ht_scale] at l ⊢
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right l)

lemma pair {x y : V} (p : Prim x) (q : Prim y) (e : parallel x y) :
    y=x ∨ y=scaleCol (-1) x := by
  obtain ⟨n,rfl⟩ := multiple p e
  obtain ⟨a,b,c,g⟩ := q
  have d : n ∣ 1 := ⟨a*x.a+b*x.u+c*x.v,by rw [← g];simp only [scaleCol];ring⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one d) with rfl|rfl
  · exact Or.inl (by simp only [scaleCol,one_mul])
  exact Or.inr rfl

def content (x : V) := Int.gcd (Int.gcd x.a x.u) x.v

lemma decompose {x : V} (h : x ≠ zero) :
    ∃ v : V, Prim v ∧ 0 < content x ∧ x = scaleCol (content x : ℤ) v := by
  let k := Int.gcd x.a x.u
  let d := content x
  have l : (d:ℤ) ∣ (k:ℤ) := Int.gcd_dvd_left ..
  have m : (d:ℤ) ∣ x.v := Int.gcd_dvd_right ..
  obtain ⟨a,e⟩ := show (d:ℤ) ∣ x.a from l.trans Int.gcd_dvd_left
  obtain ⟨b,f⟩ := show (d:ℤ) ∣ x.u from l.trans Int.gcd_dvd_right
  obtain ⟨c,g⟩ := m
  have v : (d:ℤ) ≠ 0 := by
    intro z
    rw [z,zero_mul] at e f g
    exact h (col_ext e f g)
  have t : (d:ℤ) = (x.a*Int.gcdA x.a x.u+x.u*Int.gcdB x.a x.u) * Int.gcdA k x.v +
      x.v*Int.gcdB k x.v := (Int.gcd_eq_gcd_ab k x.v).trans
    (by rw [← Int.gcd_eq_gcd_ab x.a x.u])
  refine ⟨⟨a,b,c⟩,⟨Int.gcdA x.a x.u*Int.gcdA k x.v,Int.gcdB x.a x.u*Int.gcdA k x.v,
    Int.gcdB k x.v,?_⟩,show 0 < d by omega,col_ext e f g⟩
  apply mul_left_cancel₀ v
  dsimp only
  generalize Int.gcdA x.a x.u = A at *
  generalize Int.gcdB x.a x.u = B at *
  generalize Int.gcdA k x.v = C at *
  generalize Int.gcdB k x.v = D at *
  linear_combination -t - A*C*e - B*C*f - D*g

end Heal.Split.Count

/-! ## Affine -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

theorem affine {S : Finset V} {w x y : V} {R : ℕ} {m : ℤ} (p : Prim w)
    (f : ∀ z ∈ S, ht z ≤ R) (g : ∀ z ∈ S, dot w z=m)
    (a : dot w x=0) (b : dot w y=0) (u : ht x ≤ R) (v : ht y ≤ R)
    (t : ¬ parallel x y) : S.card * ht w ≤ 18*R^2 := by
  apply plane (nonzero p) f (fun z => dot w z=0) _ (fun _ h => h) _ a b u v t
  · intro j l k d
    rw [dot_sub,g _ l,g _ d,sub_self]
  intro j l k d e
  exact below p (normal l d) (mt zero_cross.mp e)

theorem line_pairs {S : Finset V} (p : ∀ x ∈ S, Prim x)
    (e : ∀ x ∈ S, ∀ y ∈ S, parallel x y) : S.card ≤ 2 := by
  rcases eq_empty_or_nonempty S with rfl|⟨x,u⟩
  · simp
  have l : S ⊆ {x,scaleCol (-1) x} := by
    intro y v
    simpa only [mem_insert,mem_singleton] using pair (p _ u) (p _ v) (e _ u _ v)
  exact (card_le_card l).trans ((card_insert_le ..).trans_eq (by simp))

theorem cross_fiber {S : Finset V} {v w : V} {R : ℕ} (p : Prim v) (u : ht v ≤ R)
    (l : ∀ z ∈ S, ht z ≤ R) (g : ∀ z ∈ S, cross3 z v = w) :
    S.card*ht v ≤ 3*R := by
  have b (x : V) (a : x ∈ S) (y : V) (d : y ∈ S) : parallel v (diff x y) := by
    apply flip
    rw [← zero_cross]
    have e : cross3 (diff x y) v = diff (cross3 x v) (cross3 y v) := by
      apply col_ext <;> simp only [diff,cross3] <;> ring
    rw [e,g _ a,g _ d,diff_eq]
  exact (line (nonzero p) l b (fun _ h _ i z => below p (b _ h _ i) (mt diff_eq.mp z))).trans
    (by omega)

def cost (x : V) : ℝ := 1 / ht x
lemma cost_nonneg (x : V) : 0 ≤ cost x := by unfold cost; positivity
lemma cost_one (x : V) : cost x ≤ 1 := by
  by_cases h : ht x=0
  · simp [cost,h]
  exact (div_le_iff₀ (by positivity : 0 < (ht x:ℝ))).mpr (by
    rw [one_mul]
    exact_mod_cast Nat.pos_of_ne_zero h)

lemma outer {S : Finset V} {R : ℕ} (b : 0 < R) :
    ∑ x ∈ S.filter (fun x => ¬ ht x ≤ R/2), cost x ≤ S.card * (2/(R:ℝ)) := by
  let T := S.filter (fun x => ¬ ht x ≤ R/2)
  calc
    _ ≤ ∑ _x ∈ T, (2/(R:ℝ)) := sum_le_sum fun x h => by
      have t := (mem_filter.mp h).2
      unfold cost
      have v : 0 < ht x := by omega
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast (show R ≤ 2*ht x by omega)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)

end
end Heal.Split.Count

/-! ## Box -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

def box (R : ℕ) : Finset V :=
  let s := Icc (-(R:ℤ)) (R:ℤ)
  (s ×ˢ s ×ˢ s).image asTriple.symm

lemma mem_box {x : V} {R : ℕ} : x ∈ box R ↔ ht x ≤ R := by
  rw [ht_le]
  have h : x ∈ box R ↔ asTriple x ∈
      Icc (-(R:ℤ)) (R:ℤ) ×ˢ Icc (-(R:ℤ)) (R:ℤ) ×ˢ Icc (-(R:ℤ)) (R:ℤ) := by
    constructor
    · intro a
      obtain ⟨t,e,rfl⟩ := mem_image.mp a
      exact e
    intro a
    exact mem_image.mpr ⟨asTriple x,a,rfl⟩
  rw [h]
  simp only [mem_product,mem_Icc,asTriple,Equiv.coe_fn_mk]
  omega

lemma card_box (R : ℕ) : (box R).card ≤ (2*R+1)^3 := by
  unfold box
  apply card_image_le.trans
  rw [card_product,card_product,Int.card_Icc,show ((R:ℤ)+1 - -(R:ℤ)).toNat = 2*R+1 by omega]
  exact le_of_eq (by ring)

lemma card_small {R : ℕ} (u : 0 < R) {S : Finset V} (b : ∀ x ∈ S, ht x ≤ R) :
    S.card ≤ 27*R^3 := by
  have h : S ⊆ box R := fun _ t => mem_box.mpr (b _ t)
  exact (card_le_card h).trans ((card_box R).trans
    ((Nat.pow_le_pow_left (show 2*R+1 ≤ 3*R by omega) 3).trans_eq (by ring)))

end
end Heal.Split.Count

/-! ## Recip -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

theorem normals {v : V} (p : Prim v) {R : ℕ} {S : Finset V}
    (a : ∀ x ∈ S, Prim x) (u : ∀ x ∈ S, dot v x=0) (b : ∀ x ∈ S, ht x ≤ R) :
    ∑ x ∈ S, cost x ≤ 2+72*(R:ℝ)*cost v := by
  have nn := cost_nonneg v
  induction R using Nat.strong_induction_on generalizing S with
  | h R ih =>
    by_cases l : ∀ x ∈ S, ∀ y ∈ S, parallel x y
    · calc
        _ ≤ ∑ _x ∈ S, (1:ℝ) := sum_le_sum fun x _ => cost_one x
        _ = S.card := by simp
        _ ≤ 2 := by exact_mod_cast line_pairs a l
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    push_neg at l
    obtain ⟨x,h,y,k,t⟩ := l
    have e := affine p b u (u x h) (u y k) (b _ h) (b _ k) t
    have f : (S.card:ℝ)*ht v ≤ 18*(R:ℝ)^2 := by exact_mod_cast e
    have d := (ht_pos.mpr (nonzero (a x h))).trans_le (b _ h)
    have z := ht_pos.mpr (nonzero p)
    have i : (S.card:ℝ)*(2/R) ≤ 36*(R:ℝ)*cost v := by
      rw [cost,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have small := ih (R/2) (Nat.div_lt_self d (by decide))
      (S := S.filter fun x => ht x ≤ R/2)
      (fun x g => a _ (mem_filter.mp g).1) (fun x g => u _ (mem_filter.mp g).1)
      (fun _ g => (mem_filter.mp g).2)
    rw [← sum_filter_add_sum_filter_not S (fun x => ht x ≤ R/2)]
    apply (add_le_add small ((outer d).trans i)).trans
    have c : 2*((R/2:ℕ):ℝ) ≤ R := by exact_mod_cast (show 2*(R/2) ≤ R by omega)
    linarith [mul_le_mul_of_nonneg_right c nn]

theorem ambient {R : ℕ} {S : Finset V}
    (a : ∀ x ∈ S, x≠zero) (b : ∀ x ∈ S, ht x ≤ R) :
    ∑ x ∈ S, cost x ≤ 72*(R:ℝ)^2 := by
  induction R using Nat.strong_induction_on generalizing S with
  | h R ih =>
    rcases eq_empty_or_nonempty S with rfl|⟨x,h⟩
    · rw [sum_empty];positivity
    have d := (ht_pos.mpr (a x h)).trans_le (b _ h)
    have l : (S.card:ℝ) ≤ 27*(R:ℝ)^3 := by exact_mod_cast card_small d b
    have i : (S.card:ℝ)*(2/R) ≤ 54*(R:ℝ)^2 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    have small := ih (R/2) (Nat.div_lt_self d (by decide))
      (S := S.filter fun x => ht x ≤ R/2)
      (fun x g => a _ (mem_filter.mp g).1) (fun _ g => (mem_filter.mp g).2)
    rw [← sum_filter_add_sum_filter_not S (fun x => ht x ≤ R/2)]
    apply (add_le_add small ((outer d).trans i)).trans
    have c : 2*((R/2:ℕ):ℝ) ≤ R := by exact_mod_cast (show 2*(R/2) ≤ R by omega)
    linarith [pow_le_pow_left₀ (by positivity) c 2]

end
end Heal.Split.Count

/-! ## Fibers -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq β]
def fiber (T : Finset α) (f : α → β) (y : β) := T.filter (fun x => f x = y)

lemma part (T : Finset α) (f : α → β) (B : β → ℝ)
    (h : ∀ y ∈ T.image f, ((fiber T f y).card:ℝ) ≤ B y) :
    (T.card:ℝ) ≤ ∑ y ∈ T.image f, B y := by
  have v := sum_over T f (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at v
  rw [v,Nat.cast_sum]
  exact sum_le_sum h

lemma across (T : Finset α) (f : α → β) {U : Finset β} (B : β → ℝ)
    (n : ∀ y, 0 ≤ B y) (k : ∀ x ∈ T, f x ∈ U)
    (h : ∀ y ∈ T.image f, ((fiber T f y).card:ℝ) ≤ B y) :
    (T.card:ℝ) ≤ ∑ y ∈ U, B y :=
  (part T f B h).trans (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr k) fun y _ _ => n y)

def sigma (n : ℕ) := ∑ c ∈ n.divisors, (1:ℝ)/c
lemma sigma_nn (n : ℕ) : 0 ≤ sigma n := sum_nonneg fun _ _ => by positivity

theorem inv_squares (r : ℕ) : ∑ g ∈ Icc 1 r, ((1:ℝ)/g)^2 ≤ 2 := by
  cases r with
  | zero => simp
  | succ r =>
    suffices ∑ g ∈ Icc 1 (r+1), ((1:ℝ)/g)^2 ≤ 2-1/((r:ℝ)+1) from
      this.trans (sub_le_self _ (by positivity))
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [show Icc 1 (r+1+1) = insert (r+1+1) (Icc 1 (r+1)) from by ext;simp;omega,sum_insert (by simp)]
      have h := decay 1 (r+1) (by omega)
      push_cast at h ⊢
      linarith

end
end Heal.Split.Count

/-! ## Decomp -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

def unitVec (x : V) := if h : x ≠ zero then (decompose h).choose else zero

lemma unit_ok {x : V} (h : x ≠ zero) :
    Prim (unitVec x) ∧ 0 < content x ∧ x = scaleCol (content x:ℤ) (unitVec x) := by
  rw [unitVec,dif_pos h]
  exact (decompose h).choose_spec

lemma height_eq {x : V} (h : x ≠ zero) :
    content x * ht (unitVec x) = ht x := by
  have e := congrArg ht (unit_ok h).2.2
  rw [ht_scale,Int.natAbs_natCast] at e
  exact e.symm

abbrev Mat := Frame ℤ
def area (v : V) (X : Mat) := cross3 (X 1) v
lemma scalar (X : Mat) : det X = dot (cross3 (X 1) (X 2)) (X 0) := by
  simp only [det,alt,dot,cross3];ring

variable {X : Mat} {g c : ℕ} {v w : V}

lemma nzcol (e : det X ≠ 0) : X 2 ≠ zero := by
  intro f
  apply e
  rw [scalar,f]
  simp [cross3,dot,zero]

lemma expansion (s : X 2 = scaleCol (g:ℤ) v) :
    det X = g * dot (area v X) (X 0) := by
  rw [scalar,s]
  simp only [dot,area,cross3,scaleCol]
  ring

lemma nzarea (e : det X ≠ 0) (s : X 2 = scaleCol (g:ℤ) v) : area v X ≠ zero := by
  intro f
  apply e
  rw [expansion s,f]
  simp [zero,dot]

lemma factors (s : X 2 = scaleCol (g:ℤ) v) (d : area v X = scaleCol (c:ℤ) w) :
    det X = g*c * dot w (X 0) := by
  rw [expansion s,d]
  simp only [dot,scaleCol]
  ring

lemma perpendicular (b : 0 < c) (d : area v X = scaleCol (c:ℤ) w) :
    dot w (X 1)=0 ∧ dot w v=0 ∧ dot v w=0 := by
  have a : (c:ℤ) ≠ 0 := by omega
  have l (z : V) (u : dot (area v X) z=0) : dot w z=0 := by
    apply (mul_eq_zero.mp (show (c:ℤ)*dot w z=0 from ?_)).resolve_left a
    rw [d] at u
    simp only [dot,scaleCol] at u ⊢
    linear_combination u
  have r := l v (by simp only [area,dot,cross3];ring)
  exact ⟨l _ (by simp only [area,dot,cross3];ring),r,by unfold dot at r ⊢;linear_combination r⟩

end
end Heal.Split.Count

/-! ## Fix -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

structure Window (A B C : ℕ) (t : ℤ) (T : Finset Mat) : Prop where
  hi : B ≤ A
  lo : C ≤ B
  nz : t ≠ 0
  cap : t.natAbs ≤ B
  val : ∀ X ∈ T, det X=t
  left : ∀ X ∈ T, ht (X 0) ≤ A
  mid : ∀ X ∈ T, ht (X 1) ≤ B
  right : ∀ X ∈ T, ht (X 2) ≤ C

variable {A B C g c : ℕ} {t : ℤ} {T : Finset Mat} {v w : V}
lemma Window.subset (h : Window A B C t T) {U : Finset Mat} (s : U ⊆ T) :
    Window A B C t U :=
  ⟨h.hi,h.lo,h.nz,h.cap,fun _ x => h.val _ (s x),fun _ x => h.left _ (s x),
    fun _ x => h.mid _ (s x),fun _ x => h.right _ (s x)⟩

lemma Window.ne (h : Window A B C t T) (X : Mat) (x : X ∈ T) : det X ≠ 0 := by
  rw [h.val _ x];exact h.nz

theorem fixed (h : Window A B C t T) (p : Prim v) (q : Prim w) (r : ht v ≤ B)
    (a : 0 < g) (b : 0 < c)
    (s : ∀ X ∈ T, X 2 = scaleCol (g:ℤ) v) (d : ∀ X ∈ T, area v X = scaleCol (c:ℤ) w) :
    T.card * ht v * ht w ≤ 54*A^2*B := by
  rcases eq_empty_or_nonempty T with rfl|⟨Y,y⟩
  · simp
  let f (X : Mat) := X 0
  let U := T.image f
  have e : U.card*ht w ≤ 18*A^2 := by
    obtain ⟨j,k,_⟩ := perpendicular b (d Y y)
    apply affine (m:=dot w (Y 0)) q _ _ j k ((h.mid Y y).trans h.hi) (r.trans h.hi)
    · exact mt zero_cross.mpr (nzarea (h.ne _ y) (s _ y))
    · intro z i
      obtain ⟨X,x,rfl⟩ := mem_image.mp i
      exact h.left _ x
    intro z i
    obtain ⟨X,x,rfl⟩ := mem_image.mp i
    change dot w (X 0) = _
    apply mul_left_cancel₀ (by positivity : (g:ℤ)*c ≠ 0)
    rw [← factors (s X x) (d X x),← factors (s Y y) (d Y y),h.val _ x,h.val _ y]
  have l : T.card * ht v ≤ U.card * (3*B) := by
    apply slices
    intro z _
    let F := fiber T f z
    let j (X : Mat) := X 1
    have inj : Set.InjOn j F := by
      intro X x Y y t
      obtain ⟨x,l⟩ := mem_filter.mp x
      obtain ⟨y,m⟩ := mem_filter.mp y
      funext i
      rcases cases3 i with rfl|rfl|rfl
      · exact l.trans m.symm
      · exact t
      exact (s X x).trans (s Y y).symm
    change F.card * ht v ≤ _
    rw [← card_image_of_injOn inj]
    apply cross_fiber (w := scaleCol (c:ℤ) w) p r
    · intro k i
      obtain ⟨X,x,rfl⟩ := mem_image.mp i
      exact h.mid _ (mem_filter.mp x).1
    intro k i
    obtain ⟨X,x,rfl⟩ := mem_image.mp i
    exact d X (mem_filter.mp x).1
  calc
    _ ≤ U.card*(3*B)*ht w := Nat.mul_le_mul_right _ l
    _ = U.card*ht w*(3*B) := by ring
    _ ≤ 18*A^2*(3*B) := Nat.mul_le_mul_right _ e
    _ = _ := by ring

end
end Heal.Split.Count

/-! ## Slice -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

variable {A B C g c : ℕ} {t : ℤ} {T : Finset Mat} {v w : V}
lemma fixed_real (h : Window A B C t T) (p : Prim v) (q : Prim w) (r : ht v ≤ B)
    (a : 0 < g) (b : 0 < c)
    (s : ∀ X ∈ T, X 2 = scaleCol (g:ℤ) v) (d : ∀ X ∈ T, area v X = scaleCol (c:ℤ) w) :
    (T.card:ℝ) ≤ 54*(A:ℝ)^2*B*cost v*cost w := by
  have vv := ht_pos.mpr (nonzero p)
  have ww := ht_pos.mpr (nonzero q)
  rw [cost,cost,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),mul_one,
    le_div_iff₀ (by positivity)]
  simp only [mul_one]
  rw [mul_right_comm]
  exact_mod_cast fixed h p q r a b s d

lemma normal_cost {S : Finset V} (p : Prim v) (b : 0 < c) (e : c ≤ B)
    (f : ∀ w ∈ S, Prim w ∧ dot v w=0 ∧ c * ht w ≤ 2 * B * ht v) :
    ∑ w ∈ S, cost w ≤ 146*(B:ℝ)/c := by
  let R := 2*B*ht v/c
  apply (normals p (R:=R) (fun w x => (f w x).1) (fun w x => (f w x).2.1)
    (fun w x => (Nat.le_div_iff_mul_le b).mpr (by rw [mul_comm];exact (f w x).2.2))).trans
  have g := ht_pos.mpr (nonzero p)
  have l : (R:ℝ)*c ≤ 2*(B:ℝ)*ht v := by
    exact_mod_cast Nat.div_mul_le_self (2*B*ht v) c
  have k : (c:ℝ) ≤ B := by exact_mod_cast e
  have o : (R:ℝ)*cost v ≤ 2*(B:ℝ)/c := by
    rw [cost,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    exact l
  have i : (2:ℝ) ≤ 2*(B:ℝ)/c := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [mul_assoc]
  calc
    _ ≤ 2*(B:ℝ)/c + 72*(2*(B:ℝ)/c) := add_le_add i (mul_le_mul_of_nonneg_left o (by norm_num))
    _ = _ := by ring

theorem fixed_c (h : Window A B C t T) (p : Prim v) (r : ht v ≤ B)
    (a : 0 < g) (b : 0 < c) (e : c ≤ B)
    (s : ∀ X ∈ T, X 2 = scaleCol (g:ℤ) v) (d : ∀ X ∈ T, content (area v X) = c) :
    (T.card:ℝ) ≤ 7884*(A:ℝ)^2*(B:ℝ)^2*cost v*(1/c) := by
  let f (X : Mat) := unitVec (area v X)
  let L := 54*(A:ℝ)^2*B*cost v
  have data (X : Mat) (x : X ∈ T) : Prim (f X) ∧ area v X = scaleCol (c:ℤ) (f X) := by
    obtain ⟨j,_,u⟩ := unit_ok (nzarea (h.ne _ x) (s _ x))
    rw [d _ x] at u
    exact ⟨j,u⟩
  have k : (T.card:ℝ) ≤ ∑ w ∈ T.image f, L * cost w := by
    apply part
    intro w i
    obtain ⟨X,x,rfl⟩ := mem_image.mp i
    apply fixed_real (h.subset (filter_subset ..)) p (data X x).1 r a b
      (fun _ y => s _ (mem_filter.mp y).1)
    intro Y y
    obtain ⟨u,j⟩ := mem_filter.mp y
    rw [← j]
    exact (data Y u).2
  rw [← mul_sum] at k
  have j : ∑ w ∈ T.image f, cost w ≤ 146*(B:ℝ)/c := by
    apply normal_cost p b e
    intro w i
    obtain ⟨X,x,rfl⟩ := mem_image.mp i
    obtain ⟨j,y⟩ := data X x
    refine ⟨j,(perpendicular b y).2.2,?_⟩
    have z := congrArg ht y
    rw [ht_scale,Int.natAbs_natCast] at z
    rw [← z]
    exact (ht_cross (X 1) v).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h.mid _ x)))
  have nn := cost_nonneg v
  exact k.trans ((mul_le_mul_of_nonneg_left j (by unfold L;positivity : 0 ≤ L)).trans_eq
    (by unfold L;ring))

end
end Heal.Split.Count

/-! ## Sumdet -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

variable {A B C g : ℕ} {t : ℤ} {T : Finset Mat} {v : V}

lemma cross_content (h : Window A B C t T) {X : Mat} (x : X ∈ T)
    (s : X 2 = scaleCol (g:ℤ) v) : content (area v X) ∈ t.natAbs.divisors := by
  have l := factors s (unit_ok (nzarea (h.ne _ x) s)).2.2
  rw [h.val _ x] at l
  refine Nat.mem_divisors.mpr ⟨?_,by simp [h.nz]⟩
  rw [l,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem fixed_v (h : Window A B C t T) (p : Prim v) (r : ht v ≤ B)
    (a : 0 < g) (s : ∀ X ∈ T, X 2 = scaleCol (g:ℤ) v) :
    (T.card:ℝ) ≤ 7884*(A:ℝ)^2*(B:ℝ)^2*cost v*sigma t.natAbs := by
  rw [sigma,mul_sum]
  have nn := cost_nonneg v
  apply across T (fun X => content (area v X)) _ (fun _ => by positivity)
    (fun X x => cross_content h x (s X x))
  intro c i
  obtain ⟨X,x,rfl⟩ := mem_image.mp i
  have z := cross_content h x (s X x)
  apply fixed_c (h.subset (filter_subset ..)) p r a (Nat.pos_of_mem_divisors z)
    ((Nat.le_of_dvd (by simpa [Int.natAbs_pos] using h.nz) (Nat.mem_divisors.mp z).1).trans h.cap)
    (fun _ y => s _ (mem_filter.mp y).1) (fun _ y => (mem_filter.mp y).2)

lemma size_v (h : Window A B C t T) {X : Mat} (x : X ∈ T) (a : 0 < g)
    (e : content (X 2)=g) : ht (unitVec (X 2)) ≤ C/g := by
  rw [Nat.le_div_iff_mul_le a,mul_comm,← e,height_eq (nzcol (h.ne _ x))]
  exact h.right _ x

theorem fixed_g (h : Window A B C t T) (a : 0 < g) (s : ∀ X ∈ T, content (X 2)=g) :
    (T.card:ℝ) ≤ 567648*((A:ℝ)*B*C)^2*sigma t.natAbs*(1/g)^2 := by
  let f (X : Mat) := unitVec (X 2)
  let L := 7884*(A:ℝ)^2*(B:ℝ)^2*sigma t.natAbs
  have data (X : Mat) (x : X ∈ T) : Prim (f X) ∧ X 2 = scaleCol (g:ℤ) (f X) := by
    obtain ⟨j,_,u⟩ := unit_ok (nzcol (h.ne _ x))
    rw [s _ x] at u
    exact ⟨j,u⟩
  have k : (T.card:ℝ) ≤ ∑ v ∈ T.image f, L * cost v := by
    apply part
    intro v i
    obtain ⟨X,x,rfl⟩ := mem_image.mp i
    unfold L
    rw [mul_right_comm]
    apply fixed_v (h.subset (filter_subset ..)) (data X x).1
      ((size_v h x a (s X x)).trans ((Nat.div_le_self ..).trans h.lo)) a
    intro Y y
    obtain ⟨u,j⟩ := mem_filter.mp y
    rw [← j]
    exact (data Y u).2
  rw [← mul_sum] at k
  have j : ∑ v ∈ T.image f, cost v ≤ 72*((C/g:ℕ):ℝ)^2 := by
    apply ambient
    · intro v i
      obtain ⟨X,x,rfl⟩ := mem_image.mp i
      exact nonzero (data X x).1
    intro v i
    obtain ⟨X,x,rfl⟩ := mem_image.mp i
    exact size_v h x a (s X x)
  have nn := sigma_nn t.natAbs
  have v : ((C/g:ℕ):ℝ) ≤ C/(g:ℝ) := (le_div_iff₀ (by positivity)).mpr
    (by exact_mod_cast Nat.div_mul_le_self C g)
  have u := j.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v 2) (by norm_num))
  exact k.trans ((mul_le_mul_of_nonneg_left u (by unfold L;positivity : 0 ≤ L)).trans_eq
    (by unfold L;ring))

end
end Heal.Split.Count

/-! ## Counting -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

theorem det_count {A B C : ℕ} {t : ℤ} {T : Finset Mat} (h : Window A B C t T) :
    (T.card:ℝ) ≤ 1135296*((A:ℝ)*B*C)^2*sigma t.natAbs := by
  let f (X : Mat) := content (X 2)
  let L := 567648*((A:ℝ)*B*C)^2*sigma t.natAbs
  have nn : 0 ≤ L := by have := sigma_nn t.natAbs;unfold L;positivity
  have ok (X : Mat) (x : X ∈ T) : f X ∈ Icc 1 C := by
    have u := nzcol (h.ne _ x)
    obtain ⟨p,a,_⟩ := unit_ok u
    refine mem_Icc.mpr ⟨a,?_⟩
    exact (Nat.le_mul_of_pos_right (content (X 2)) (ht_pos.mpr (nonzero p))).trans
      ((height_eq u).le.trans (h.right _ x))
  have d : (T.card:ℝ) ≤ ∑ g ∈ Icc 1 C, L * (1/(g:ℝ))^2 := by
    apply across T f _ (fun _ => by positivity) ok
    intro g i
    obtain ⟨X,x,rfl⟩ := mem_image.mp i
    exact fixed_g (h.subset (filter_subset ..)) (mem_Icc.mp (ok _ x)).1
      (fun _ y => (mem_filter.mp y).2)
  rw [← mul_sum] at d
  exact d.trans ((mul_le_mul_of_nonneg_left (inv_squares C) nn).trans_eq (by unfold L;ring))

def cage (A B C : ℕ) : Finset Mat :=
  (box A ×ˢ box B ×ˢ box C).image (fun z => ![z.1,z.2.1,z.2.2])

lemma mem_cage {X : Mat} {A B C : ℕ} :
    X ∈ cage A B C ↔ ht (X 0) ≤ A ∧ ht (X 1) ≤ B ∧ ht (X 2) ≤ C := by
  simp only [cage,mem_image,mem_product,mem_box]
  constructor
  · rintro ⟨⟨x,y,z⟩,g,rfl⟩
    exact g
  intro h
  refine ⟨⟨X 0,X 1,X 2⟩,h,?_⟩
  funext i
  rcases cases3 i with rfl|rfl|rfl <;> rfl

end
end Heal.Split.Count

/-! ## Radii -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

def len (x : V) : ℝ := Real.sqrt ((x.a:ℝ)^2+(x.u:ℝ)^2+(x.v:ℝ)^2)
lemma ht_len (x : V) : (ht x:ℝ) ≤ len x := by
  unfold ht len
  rw [Nat.cast_max,Nat.cast_max,Int.cast_natAbs,Int.cast_natAbs,Int.cast_natAbs,Int.cast_abs,Int.cast_abs,Int.cast_abs]
  refine max_le (Real.le_sqrt_of_sq_le ?_) (max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  all_goals rw [sq_abs];nlinarith [sq_nonneg (x.a:ℝ),sq_nonneg (x.u:ℝ),sq_nonneg (x.v:ℝ)]

def matrices (A B C : ℝ) (t : ℤ) : Finset Mat :=
  (cage ⌊A⌋₊ ⌊B⌋₊ ⌊C⌋₊).filter fun X =>
    det X=t ∧ len (X 0) ≤ A ∧ len (X 1) ≤ B ∧ len (X 2) ≤ C

lemma mem_matrices {t : ℤ} {A B C : ℝ} {X : Mat} :
    X ∈ matrices A B C t ↔ det X=t ∧ len (X 0) ≤ A ∧ len (X 1) ≤ B ∧ len (X 2) ≤ C := by
  rw [matrices,mem_filter,mem_cage]
  exact ⟨And.right,fun h => ⟨⟨Nat.le_floor ((ht_len _).trans h.2.1),
    Nat.le_floor ((ht_len _).trans h.2.2.1),Nat.le_floor ((ht_len _).trans h.2.2.2)⟩,h⟩⟩

theorem proposition7 {A B C : ℝ} (ab : B ≤ A) (bc : C ≤ B) (c : 1 ≤ C)
    {t : ℤ} (n : 1 ≤ |(t:ℝ)|) (d : |(t:ℝ)| ≤ B) :
    ((matrices A B C t).card:ℝ) ≤ 1135296*(A*B*C)^2*sigma t.natAbs := by
  have z : t ≠ 0 := by intro e;norm_num [e] at n
  have m : t.natAbs ≤ ⌊B⌋₊ := Nat.le_floor (by rw [Int.cast_natAbs,Int.cast_abs];exact d)
  have h (X : Mat) (x : X ∈ matrices A B C t) := mem_cage.mp (mem_filter.mp x).1
  apply (det_count (T:=matrices A B C t) (A:=⌊A⌋₊) (C:=⌊C⌋₊)
    ⟨Nat.floor_mono ab,Nat.floor_mono bc,z,m,fun X x => (mem_matrices.mp x).1,
      fun X x => (h X x).1,fun X x => (h X x).2.1,fun X x => (h X x).2.2⟩).trans
  have p := le_trans zero_le_one c
  have q := p.trans bc
  have e := q.trans ab
  apply mul_le_mul_of_nonneg_right _ (sigma_nn _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul (mul_le_mul (Nat.floor_le e) (Nat.floor_le q) (by positivity) e)
    (Nat.floor_le p) (by positivity) (by positivity)

end
end Heal.Split.Count

/-! ## RowVec -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

abbrev Lat := AddSubgroup (Row ℤ)
def coords : V ≃ Row ℤ where
  toFun x := ![x.a,x.u,x.v]
  invFun r := ⟨r 0,r 1,r 2⟩
  left_inv _ := rfl
  right_inv r := funext fun i => by rcases cases3 i with rfl|rfl|rfl <;> rfl

def belongs (L : Lat) (x : V) := coords x ∈ L
variable {L : Lat} {x y z : V}

lemma belongs.sub (h : belongs L x) (g : belongs L y) : belongs L (diff x y) := by
  have e : coords (diff x y) = coords x - coords y :=
    funext fun i => by rcases cases3 i with rfl|rfl|rfl <;> rfl
  rw [belongs,e]
  exact L.sub_mem h g

lemma belongs.mul (h : belongs L x) (j : ℤ) : belongs L (scaleCol j x) := by
  have e : coords (scaleCol j x) = j • coords x :=
    funext fun i => by rcases cases3 i with rfl|rfl|rfl <;> exact (smul_eq_mul ..).symm
  rw [belongs,e]
  exact L.zsmul_mem h _

def triple (x y z : V) := dot (cross3 x y) z
lemma cyc (x y z : V) : triple x y z = triple y z x := by
  simp only [triple,dot,cross3];ring
lemma as_det (x y z : V) : triple x y z = det ![x,y,z] := by
  simp [det,alt,dot,cross3,triple];ring

lemma ht_dot (x y : V) : (dot x y).natAbs ≤ 3*ht x*ht y := by
  obtain ⟨a,b,c⟩ := ht_le.mp (le_refl (ht x))
  obtain ⟨d,e,f⟩ := ht_le.mp (le_refl (ht y))
  have i := Nat.mul_le_mul a d
  have j := Nat.mul_le_mul b e
  have k := Nat.mul_le_mul c f
  simp only [← Int.natAbs_mul] at i j k
  unfold dot
  rw [mul_assoc]
  omega

lemma volume (x y z : V) : (triple x y z).natAbs ≤ 6*ht x*ht y*ht z := by
  apply (ht_dot ..).trans
  exact (Nat.mul_le_mul_right (ht z) (Nat.mul_le_mul_left 3 (ht_cross x y))).trans_eq (by ring)

end
end Heal.Split.Count

/-! ## Reduce -/

namespace Heal.Split.Count
open Action Finset

lemma nearest (a b : ℤ) (h : a ≠ 0) : ∃ k : ℤ, 2*(b-k*a).natAbs ≤ a.natAbs := by
  have p := Int.emod_nonneg b h
  have q := Int.emod_lt b h
  have s := Int.emod_add_ediv b a
  by_cases i : 2*(b%a) ≤ (a.natAbs:ℤ)
  · refine ⟨b/a,?_⟩
    rw [mul_comm (b/a)]
    omega
  by_cases l : 0 < a
  · refine ⟨b/a+1,?_⟩
    rw [add_mul,one_mul,mul_comm (b/a)]
    omega
  refine ⟨b/a-1,?_⟩
  rw [sub_mul,one_mul,mul_comm (b/a)]
  omega

lemma estimate_remainder (a b c d : ℤ) {U M : ℕ}
    (p : a.natAbs = U) (q : 2 * b.natAbs ≤ U) (e : c.natAbs ≤ U)
    (j : (a*d-c*b).natAbs ≤ M) : 2 * U * d.natAbs ≤ 2*M + U^2 := by
  have w : (a*d).natAbs ≤ M + (c*b).natAbs := by omega
  rw [Int.natAbs_mul,Int.natAbs_mul,p] at w
  have f := Nat.mul_le_mul e q
  linarith

lemma reduced {x z : V} (h : x ≠ zero) :
    ∃ k : ℤ, 2*ht x*ht (diff z (scaleCol k x)) ≤ 2*ht (cross3 x z) + (ht x)^2 := by
  have b : x.a.natAbs=ht x ∨ x.u.natAbs=ht x ∨ x.v.natAbs=ht x := by unfold ht;omega
  have u := ht_pos.mpr h
  obtain ⟨a,c,d⟩ := ht_le.mp (le_refl (ht x))
  have l (k : ℤ) : cross3 x (diff z (scaleCol k x)) = cross3 x z := by
    apply col_ext <;> simp only [cross3,diff,scaleCol] <;> ring
  have m (y : V) (t : cross3 x y = cross3 x z)
      (q : (x.a.natAbs=ht x ∧ 2*y.a.natAbs ≤ ht x) ∨
        (x.u.natAbs=ht x ∧ 2*y.u.natAbs ≤ ht x) ∨
        (x.v.natAbs=ht x ∧ 2*y.v.natAbs ≤ ht x)) :
      2*ht x*ht y ≤ 2*ht (cross3 x z) + (ht x)^2 := by
    have r := ht_le.mp (le_of_eq (congrArg ht t))
    simp only [cross3,mul_comm y.a x.u,mul_comm y.a x.v,mul_comm y.u x.v] at r
    have ar := r.1
    have br := r.2.1
    have cr := r.2.2
    have w : y.a.natAbs=ht y ∨ y.u.natAbs=ht y ∨ y.v.natAbs=ht y := by unfold ht;omega
    rcases q with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;>
      rcases w with o|o|o <;> rw [← o]
    · nlinarith
    · exact estimate_remainder _ _ _ _ i j c cr
    · exact estimate_remainder _ _ _ _ i j d (by rw [← neg_sub,Int.natAbs_neg];exact br)
    · exact estimate_remainder _ _ _ _ i j a (by rw [← neg_sub,Int.natAbs_neg];exact cr)
    · nlinarith
    · exact estimate_remainder _ _ _ _ i j d ar
    · exact estimate_remainder _ _ _ _ i j a br
    · exact estimate_remainder _ _ _ _ i j c (by rw [← neg_sub,Int.natAbs_neg];exact ar)
    nlinarith
  rcases b with i|i|i
  · obtain ⟨k,q⟩ := nearest x.a z.a (by omega)
    exact ⟨k,m _ (l k) (Or.inl ⟨i,q.trans_eq i⟩)⟩
  · obtain ⟨k,q⟩ := nearest x.u z.u (by omega)
    exact ⟨k,m _ (l k) (Or.inr (Or.inl ⟨i,q.trans_eq i⟩))⟩
  obtain ⟨k,q⟩ := nearest x.v z.v (by omega)
  exact ⟨k,m _ (l k) (Or.inr (Or.inr ⟨i,q.trans_eq i⟩))⟩

end Heal.Split.Count

/-! ## Pick -/

namespace Heal.Split.Count
open Action
open scoped Classical

structure Minima (L : Lat) (x y z : V) : Prop where
  first : belongs L x
  second : belongs L y
  third : belongs L z
  nz : x ≠ zero
  ind : ¬ parallel x y
  full : triple x y z ≠ 0
  m₁ : ∀ a, belongs L a → a ≠ zero → ht x ≤ ht a
  m₂ : ∀ a, belongs L a → ¬parallel x a → ht y ≤ ht a
  m₃ : ∀ a, belongs L a → triple x y a ≠ 0 → ht z ≤ ht a

variable {L : Lat} {x y z : V} {h : ℕ}
lemma Minima.xy (m : Minima L x y z) : ht x ≤ ht y :=
  m.m₁ _ m.second (fun e => m.ind (by rw [e];simp [zero,parallel,dep]))

lemma Minima.yz (m : Minima L x y z) : ht y ≤ ht z := by
  apply m.m₂ _ m.third
  intro e
  apply m.full
  rw [cyc,cyc,as_det]
  exact (flip e).det_zero _

def Full (L : Lat) (h : ℕ) := ∀ x : V, belongs L (scaleCol (h:ℤ) x)
lemma Full.axes (u : Full L h) : belongs L ⟨h,0,0⟩ ∧ belongs L ⟨0,h,0⟩ ∧ belongs L ⟨0,0,h⟩ := by
  exact ⟨by simpa [scaleCol] using u ⟨1,0,0⟩,by simpa [scaleCol] using u ⟨0,1,0⟩,
    by simpa [scaleCol] using u ⟨0,0,1⟩⟩

lemma pick (p : V → Prop) (a : ∃ x, p x) : ∃ x, p x ∧ ∀ y, p y → ht x ≤ ht y := by
  have q : ∃ n, ∃ x, p x ∧ ht x=n := a.elim fun x h => ⟨_,x,h,rfl⟩
  obtain ⟨x,u,v⟩ := Nat.find_spec q
  exact ⟨x,u,fun y b => v.le.trans (Nat.find_min' q ⟨y,b,rfl⟩)⟩

theorem minima (u : Full L h) (p : 0<h) : ∃ x y z, Minima L x y z ∧ ht z ≤ h := by
  obtain ⟨a,b,c⟩ := u.axes
  have v : (h:ℤ) ≠ 0 := by omega
  obtain ⟨x,⟨l,d⟩,m⟩ := pick (fun x => belongs L x ∧ x ≠ zero)
    ⟨_,a,fun e => v (congrArg Col.a e)⟩
  have t : ∃ y, belongs L y ∧ ¬ parallel x y := by
    by_contra! e
    have g := through d (e _ a) (e _ b)
    simp [parallel,dep,p.ne'] at g
  obtain ⟨y,⟨r,f⟩,n⟩ := pick (fun y => belongs L y ∧ ¬parallel x y) t
  have i : ∃ z, (belongs L z ∧ triple x y z ≠ 0) ∧ ht z ≤ h := by
    apply Classical.byContradiction
    intro e
    apply f
    apply zero_cross.mp
    have w (z : V) (i : belongs L z) (s : ht z ≤ h) : triple x y z = 0 := by
      by_contra q
      exact e ⟨z,⟨i,q⟩,s⟩
    have v₁ := w _ a (by simp [ht])
    have v₂ := w _ b (by simp [ht])
    have v₃ := w _ c (by simp [ht])
    simp [triple,dot,p.ne'] at v₁ v₂ v₃
    exact col_ext v₁ v₂ v₃
  obtain ⟨k,o,s⟩ := i
  obtain ⟨z,⟨j,g⟩,w⟩ := pick (fun z => belongs L z ∧ triple x y z ≠ 0) ⟨k,o⟩
  exact ⟨x,y,z,⟨l,r,j,d,f,g,fun _ t e => m _ ⟨t,e⟩,fun _ t e => n _ ⟨t,e⟩,
    fun _ t e => w _ ⟨t,e⟩⟩,(w _ o).trans s⟩

end Heal.Split.Count

/-! ## Spacing -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical

variable {L : Lat} {x y z : V}
theorem Minima.spacing (m : Minima L x y z) {a : V} (u : belongs L a) (n : ¬ parallel x a) :
    ht x * ht y ≤ 2 * ht (cross3 x a) := by
  obtain ⟨k,h⟩ := reduced (z:=a) m.nz
  have l : ¬ parallel x (diff a (scaleCol k x)) := by
    rw [← zero_cross]
    have e : cross3 x (diff a (scaleCol k x)) = cross3 x a := by
      apply col_ext <;> simp only [cross3,diff,scaleCol] <;> ring
    rw [e,zero_cross]
    exact n
  have r := m.m₂ _ (u.sub (m.first.mul k)) l
  nlinarith [m.xy]

theorem Minima.coset (m : Minima L x y z) {S : Finset V}
    (d : ∀ a ∈ S, ht a ≤ ht z)
    (e : ∀ a ∈ S, ∀ b ∈ S, belongs L (diff a b) ∧ ht (diff a b) < ht z) :
    S.card * (ht x * ht y) ≤ 27 * (ht z)^2 := by
  let T := S.image (fun a => scaleCol (2:ℤ) (cross3 x a))
  have eval (a b : V) :
      diff (scaleCol (2:ℤ) (cross3 x a)) (scaleCol (2:ℤ) (cross3 x b)) =
      scaleCol (2:ℤ) (cross3 x (diff a b)) := by
    apply col_ext <;> simp only [cross3,diff,scaleCol] <;> ring
  have img (a b : V) : ht (diff (scaleCol (2:ℤ) (cross3 x a)) (scaleCol (2:ℤ) (cross3 x b))) =
      2 * ht (cross3 x (diff a b)) := by rw [eval,ht_scale];rfl
  have sep (a b : V) :
      scaleCol (2:ℤ) (cross3 x a) = scaleCol (2:ℤ) (cross3 x b) ↔ parallel x (diff a b) := by
    rw [← diff_eq,← ht_zero,img,← zero_cross,← ht_zero]
    omega
  have p : T.card * (ht x * ht y) ≤ 9 * ht x * ht z := by
    apply le_trans _ (show 2*(4 * ht x * ht z) + ht x * ht y ≤ 9 * ht x * ht z by nlinarith [m.yz])
    apply line (show cross3 x y ≠ zero from mt zero_cross.mp m.ind)
    · intro a i
      obtain ⟨b,k,rfl⟩ := mem_image.mp i
      rw [ht_scale]
      change 2 * ht (cross3 x b) ≤ _
      exact (Nat.mul_le_mul_left 2 ((ht_cross ..).trans (Nat.mul_le_mul_left _ (d _ k)))).trans_eq
        (by ring)
    · intro a i b j
      obtain ⟨c,l,rfl⟩ := mem_image.mp i
      obtain ⟨f,k,rfl⟩ := mem_image.mp j
      have h : dot (cross3 x y) (diff c f) = 0 := by
        by_contra g
        exact (not_le_of_gt (e _ l _ k).2) (m.m₃ _ (e _ l _ k).1 g)
      have o := normal (show dot (cross3 x y) x=0 by simp only [cross3,dot];ring) h
      rw [eval]
      obtain ⟨⟨r,s⟩,t⟩ := o
      simp only [parallel,dep,scaleCol]
      exact ⟨⟨by linear_combination 2*r,by linear_combination 2*s⟩,by linear_combination 2*t⟩
    intro a i b j ne
    obtain ⟨c,l,rfl⟩ := mem_image.mp i
    obtain ⟨f,k,rfl⟩ := mem_image.mp j
    rw [img]
    exact m.spacing (e _ l _ k).1 (mt (sep c f).mpr ne)
  have l : S.card * ht x ≤ T.card * (3*ht z) := by
    apply slices
    intro a _
    apply le_trans _ (show 2*ht z+ht x ≤ 3*ht z by have := m.xy.trans m.yz;omega)
    apply line m.nz
    · exact fun b i => d _ (mem_filter.mp i).1
    · exact fun b i c j => (sep b c).mp ((mem_filter.mp i).2.trans (mem_filter.mp j).2.symm)
    exact fun b i c j ne => m.m₁ _ (e _ (mem_filter.mp i).1 _ (mem_filter.mp j).1).1 (mt diff_eq.mp ne)
  apply le_of_mul_le_mul_right _ (ht_pos.mpr m.nz)
  calc
    _ = S.card*ht x*(ht x*ht y) := by ring
    _ ≤ T.card*(3*ht z)*(ht x*ht y) := Nat.mul_le_mul_right _ l
    _ = T.card*(ht x*ht y)*(3*ht z) := by ring
    _ ≤ 9*ht x*ht z*(3*ht z) := Nat.mul_le_mul_right _ p
    _ = _ := by ring

end Heal.Split.Count

/-! ## Product -/

namespace Heal.Split.Count
open Finset
open scoped Classical
noncomputable section

def block (r : ℕ) : Finset V :=
  let s := Ico 0 (r:ℤ)
  (s ×ˢ s ×ˢ s).image (Action.asTriple.symm)

lemma block_card (r : ℕ) : (block r).card = r^3 := by
  unfold block
  rw [card_image_of_injective _ (Action.asTriple.symm.injective)]
  simp [card_product,Int.card_Ico]
  ring

lemma block_bounds {r : ℕ} {a : V} (u : a ∈ block r) :
    0 ≤ a.a ∧ a.a < r ∧ 0 ≤ a.u ∧ a.u < r ∧ 0 ≤ a.v ∧ a.v < r := by
  obtain ⟨⟨x,y,z⟩,v,rfl⟩ := mem_image.mp u
  simp only [mem_product,mem_Ico] at v
  exact ⟨v.1.1,v.1.2,v.2.1.1,v.2.1.2,v.2.2⟩

theorem Minima.product {L : Lat} {x y z : V} (m : Minima L x y z) (u : 0<L.index) :
    ht x * ht y * ht z ≤ 27*L.index := by
  let S := block (ht z)
  let f (a : V) := (QuotientAddGroup.mk (coords a) : Row ℤ ⧸ L)
  have p : (S.image f).card ≤ L.index := by
    rw [AddSubgroup.index_eq_card] at u ⊢
    letI := Nat.finite_of_card_ne_zero u.ne'
    letI := Fintype.ofFinite (Row ℤ ⧸ L)
    rw [Nat.card_eq_fintype_card]
    exact card_le_univ _
  have q : S.card * (ht x * ht y) ≤ (S.image f).card * (27*(ht z)^2) := by
    apply slices
    intro w _
    apply m.coset
    · intro a i
      have := block_bounds (mem_filter.mp i).1
      rw [ht_le]
      omega
    intro a i b j
    obtain ⟨k,v⟩ := mem_filter.mp i
    obtain ⟨l,t⟩ := mem_filter.mp j
    have e : coords a - coords b ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp (v.trans t.symm)
    have g : coords (diff a b) = coords a - coords b :=
      funext fun i => by rcases cases3 i with rfl|rfl|rfl <;> rfl
    rw [belongs,g]
    refine ⟨e,?_⟩
    have c := block_bounds k
    have d := block_bounds l
    generalize ht z = R at c d ⊢
    simp only [ht,diff]
    omega
  have o := (ht_pos.mpr m.nz).trans_le (m.xy.trans m.yz)
  apply le_of_mul_le_mul_right _ (pow_pos o 2)
  calc
    _ = S.card*(ht x*ht y) := by unfold S;rw [block_card];ring
    _ ≤ _ := q
    _ ≤ L.index*(27*(ht z)^2) := Nat.mul_le_mul_right _ p
    _ = _ := by ring

end
end Heal.Split.Count

/-! ## Transpose -/

namespace Heal.Split.Count
open Action
open scoped Classical
noncomputable section

def tr {K : Type} (X : Frame K) : Frame K :=
  ![⟨(X 0).a,(X 1).a,(X 2).a⟩,⟨(X 0).u,(X 1).u,(X 2).u⟩,⟨(X 0).v,(X 1).v,(X 2).v⟩]

lemma tr_tr {K : Type} (X : Frame K) : tr (tr X) = X := by
  funext i
  rcases cases3 i with rfl|rfl|rfl <;> rfl

lemma det_tr {K : Type} [CommRing K] (X : Frame K) : det (tr X) = det X := by
  simp [tr,det,alt];ring

lemma tr_apply {K : Type} [CommRing K] (X : Frame K) (v : Col K) :
    mult (tr X) v = ⟨dot (X 0) v,dot (X 1) v,dot (X 2) v⟩ := rfl

lemma by_three {K : Type} (X : Frame K) : ![X 0,X 1,X 2]=X := by
  funext i
  rcases cases3 i with rfl|rfl|rfl <;> rfl

def Rows (L : Lat) (X : Mat) := ∀ i, belongs L (tr X i)
lemma of_rows {L : Lat} {x y z : V} (a : belongs L x) (b : belongs L y) (c : belongs L z) :
    Rows L (tr ![x,y,z]) := by
  intro i
  rw [tr_tr]
  rcases cases3 i with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

variable {r : ℕ} (s : Params r) {X Y : Mat}
lemma orbit_rows (e : s.Orbit X Y) : Rows (lattice s X) Y := by
  obtain ⟨a,b,c⟩ := lattice_rows s X Y e
  intro i
  unfold belongs
  rcases cases3 i with rfl|rfl|rfl
  · convert a using 1
    funext j
    rcases cases3 j with rfl|rfl|rfl <;> rfl
  · convert b using 1
    funext j
    rcases cases3 j with rfl|rfl|rfl <;> rfl
  convert c using 1
  funext j
  rcases cases3 j with rfl|rfl|rfl <;> rfl

variable [hr : Fact r.Prime]
lemma local_rows (e : Rows (lattice s X) Y) (j : Place) :
    ∃ G : Frame (ZMod (place s j)), modFrame (place s j) Y = act G (modFrame (place s j) X) := by
  obtain ⟨a,h⟩ := (red_iff ..).mp ((in_lattice s X _).mp (e 0) j)
  obtain ⟨b,k⟩ := (red_iff ..).mp ((in_lattice s X _).mp (e 1) j)
  obtain ⟨c,l⟩ := (red_iff ..).mp ((in_lattice s X _).mp (e 2) j)
  refine ⟨tr ![a,b,c],?_⟩
  funext i
  rw [act,tr_apply]
  rcases cases3 i with rfl|rfl|rfl
  · exact col_ext (h 0).symm (k 0).symm (l 0).symm
  · exact col_ext (h 1).symm (k 1).symm (l 1).symm
  exact col_ext (h 2).symm (k 2).symm (l 2).symm

end
end Heal.Split.Count

/-! ## PrimeSq -/

namespace Heal.Split.Count
open Action
open scoped Classical
noncomputable section

lemma proportional {K : Type} [Field K] {x y : Col K} (n : x ≠ ⟨0,0,0⟩) (h : parallel x y) :
    ∃ a : K, y = scaleCol a x := by
  obtain ⟨⟨u,v⟩,w⟩ := h
  by_cases l : x.a=0
  · by_cases m : x.u=0
    · have g : x.v ≠ 0 := fun e => n (col_ext l m e)
      refine ⟨y.v/x.v,col_ext ?_ ?_ ?_⟩
      · simp only [scaleCol];field_simp;linear_combination -v
      · simp only [scaleCol];field_simp;linear_combination -w
      exact (div_mul_cancel₀ _ g).symm
    refine ⟨y.u/x.u,col_ext ?_ (div_mul_cancel₀ _ m).symm ?_⟩
    · simp only [scaleCol];field_simp;linear_combination -u
    simp only [scaleCol];field_simp;linear_combination w
  refine ⟨y.a/x.a,col_ext (div_mul_cancel₀ _ l).symm ?_ ?_⟩
  · simp only [scaleCol];field_simp;linear_combination u
  simp only [scaleCol];field_simp;linear_combination v

lemma congruent {p : ℕ} [NeZero p] {x y : V} {a : ZMod p}
    (h : cast p y = scaleCol a (cast p x)) :
    ∃ v : V, diff y (scaleCol (a.val:ℤ) x) = scaleCol (p:ℤ) v := by
  have k (u w : ℤ) (e : (w:ZMod p) = a * (u:ZMod p)) : (p:ℤ) ∣ w - a.val * u :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (by simp [e])
  obtain ⟨t,i⟩ := k _ _ (show (y.a:ZMod p) = a * x.a from congrArg Col.a h)
  obtain ⟨r,j⟩ := k _ _ (show (y.u:ZMod p) = a * x.u from congrArg Col.u h)
  obtain ⟨s,l⟩ := k _ _ (show (y.v:ZMod p) = a * x.v from congrArg Col.v h)
  exact ⟨⟨t,r,s⟩,col_ext i j l⟩

lemma sq_dvd {p : ℕ} [NeZero p] {Y : Mat} {a b : ZMod p}
    (e : cast p (Y 1) = scaleCol a (cast p (Y 0)))
    (f : cast p (Y 2) = scaleCol b (cast p (Y 0))) : (p:ℤ)*p ∣ det Y := by
  obtain ⟨u,c⟩ := congruent e
  obtain ⟨v,d⟩ := congruent f
  refine ⟨triple (Y 0) u v,?_⟩
  have k (r s : ℤ) : det Y = triple (Y 0) (diff (Y 1) (scaleCol r (Y 0)))
      (diff (Y 2) (scaleCol s (Y 0))) := by
    simp only [det,alt,dot,cross3,triple,diff,scaleCol];ring
  rw [k a.val b.val,c,d]
  simp only [triple,dot,cross3,scaleCol]
  ring

lemma weight_dvd {p : ℕ} [Fact p.Prime] {X Y : Mat}
    (n : cast p (X 0) ≠ ⟨0,0,0⟩) {G : Frame (ZMod p)}
    (e : modFrame p Y = act G (modFrame p X)) :
    ((rankWeight p X * rankTwo p X:ℕ):ℤ) ∣ det Y := by
  let Z := fun i => cast p (X i)
  unfold rankWeight rankTwo
  rw [det_cast]
  by_cases u : OneRank Z
  · have v : det Z=0 := u.1.det_zero (Z 2)
    rw [if_pos u,if_pos v,Nat.cast_mul]
    have g (i : Fin 3) (w : parallel (Z 0) (Z i)) :
        ∃ a, cast p (Y i) = scaleCol a (cast p (Y 0)) := by
      obtain ⟨a,b⟩ := proportional (x:=Z 0) n w
      refine ⟨a,?_⟩
      change modFrame p Y i = scaleCol a (modFrame p Y 0)
      rw [e]
      change mult G (Z i) = scaleCol a (mult G (Z 0))
      rw [b]
      apply col_ext <;> simp only [mult,scaleCol] <;> ring
    exact sq_dvd (g 1 u.1).choose_spec (g 2 u.2).choose_spec
  rw [if_neg u,one_mul]
  by_cases v : det Z=0
  · rw [if_pos v,← ZMod.intCast_zmod_eq_zero_iff_dvd,det_cast]
    change det (modFrame p Y) = 0
    rw [e]
    unfold act
    rw [det_mult]
    exact mul_eq_zero_of_right _ v
  rw [if_neg v,Nat.cast_one]
  exact one_dvd _

end
end Heal.Split.Count

/-! ## Regular -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

structure Regular (L : Lat) (h : ℕ) : Prop where
  pos : 0 < h
  idx : 0 < L.index
  full : Full L h
  div : ∀ X : Mat, Rows L X → (L.index:ℤ) ∣ det X

lemma Regular.dvd {L : Lat} {h : ℕ} (d : Regular L h) {x y z : V}
    (a : belongs L x) (b : belongs L y) (c : belongs L z) : (L.index:ℤ) ∣ triple x y z := by
  have g := d.div _ (of_rows a b c)
  rw [det_tr,← as_det] at g
  exact g

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) {X : Mat}
omit hr in
lemma distinct : Function.Injective (place s) := by
  rintro (_|i) (_|j) e
  · rfl
  · exact False.elim ((s.bigger j).ne e)
  · exact False.elim ((s.bigger i).ne e.symm)
  exact congrArg some (s.inj e)

lemma weights (p : ℕ) [Fact p.Prime] (X : Mat) :
    0 < rankWeight p X * rankTwo p X ∧ rankWeight p X * rankTwo p X ∣ p^2 := by
  have q := (Fact.out : p.Prime).pos
  unfold rankWeight rankTwo
  split <;> split <;> simp [pow_two,q]

theorem regular (a : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩) :
    Regular (lattice s X) s.h := by
  have i : (lattice s X).index = ∏ j, rankWeight (place s j) X * rankTwo (place s j) X :=
    by rw [lattice_index s X a,prod_mul_distrib,D₂_prod,D₃]
  refine ⟨Nat.mul_pos hr.out.pos s.Lpos,?_,?_,?_⟩
  · rw [i]
    exact prod_pos (fun _ _ => (weights _ X).1)
  · intro x
    have g : coords (scaleCol (s.h:ℤ) x) = (s.h:ℤ) • coords x :=
      funext fun k => by rcases cases3 k with rfl|rfl|rfl <;> exact (smul_eq_mul ..).symm
    rw [belongs,g]
    exact sublattice s _ _
  intro Y e
  rw [i,Nat.cast_prod]
  apply Fintype.prod_dvd_of_coprime
  · intro j k t
    have v := (Nat.coprime_primes (primePlace s j).out (primePlace s k).out).mpr ((distinct s).ne t)
    exact (((v.pow 2 2).isCoprime.of_isCoprime_of_dvd_left
      (by dsimp only;exact_mod_cast (weights (place s j) X).2)).of_isCoprime_of_dvd_right
      (by dsimp only;exact_mod_cast (weights (place s k) X).2))
  intro j
  obtain ⟨G,h⟩ := local_rows s e j
  exact weight_dvd (a j) h

end
end Heal.Split.Count

/-! ## Cramer -/

namespace Heal.Split.Count
open Action Finset
noncomputable section

def cof (x y z : V) : Mat := ![cross3 y z,cross3 z x,cross3 x y]
lemma cof_det (x y z : V) : det (cof x y z) = (triple x y z)^2 := by
  simp [cof,det,triple,dot,cross3,alt]
  ring

lemma tr_act (X Y : Mat) : tr (act X Y) = act (tr Y) (tr X) := by
  funext i
  rcases cases3 i with rfl|rfl|rfl <;> apply col_ext <;> simp [act,mult,tr] <;> ring

lemma act_right {W X Y : Mat} (g : det W ≠ 0) (e : act X W = act Y W) : X = Y := by
  have h := congrArg tr e
  rw [tr_act,tr_act] at h
  have t : tr X = tr Y := by
    funext i
    have a := congrArg (adj (tr W)) (congrFun h i)
    unfold act at a
    rw [left_adj,left_adj,det_tr] at a
    exact col_ext (mul_left_cancel₀ g (congrArg Col.a a)) (mul_left_cancel₀ g (congrArg Col.u a))
      (mul_left_cancel₀ g (congrArg Col.v a))
  simpa only [tr_tr] using congrArg tr t

def divide (I : ℕ) (x : V) : V := ⟨x.a/I,x.u/I,x.v/I⟩
def convertMat (I : ℕ) (x y z : V) (Y : Mat) : Mat :=
  fun i => divide I (act Y (cof x y z) i)

lemma scale_det (u : ℤ) (Y : Mat) : det (fun i => scaleCol u (Y i)) = u^3 * det Y := by
  simp only [det,alt,scaleCol]
  ring

lemma map_cross (Y : Mat) (x y : V) : mult Y (cross3 x y) =
    ⟨triple x y (tr Y 0),triple x y (tr Y 1),triple x y (tr Y 2)⟩ := by
  apply col_ext <;> simp [tr,mult,dot,triple] <;> ring

end
end Heal.Split.Count

/-! ## Integral -/

namespace Heal.Split.Count
open Action Finset
noncomputable section

variable {L : Lat} {x y z : V} {h R : ℕ} {Y : Mat}

lemma integral_col (d : Regular L h) (a : belongs L x) (b : belongs L y) (e : Rows L Y) :
    scaleCol (L.index:ℤ) (divide L.index (mult Y (cross3 x y))) = mult Y (cross3 x y) := by
  rw [map_cross]
  exact col_ext (Int.mul_ediv_cancel' (d.dvd a b (e 0)))
    (Int.mul_ediv_cancel' (d.dvd a b (e 1))) (Int.mul_ediv_cancel' (d.dvd a b (e 2)))

lemma integral (d : Regular L h) (m : Minima L x y z) (e : Rows L Y) :
    (fun i => scaleCol (L.index:ℤ) (convertMat L.index x y z Y i)) = act Y (cof x y z) := by
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · exact integral_col d m.second m.third e
  · exact integral_col d m.third m.first e
  exact integral_col d m.first m.second e

lemma change_inj (d : Regular L h) (m : Minima L x y z) :
    Set.InjOn (convertMat L.index x y z) {Y : Mat | Rows L Y} := by
  intro X a Y b e
  apply act_right (W:=cof x y z) (by rw [cof_det];exact pow_ne_zero _ m.full)
  rw [← integral d m a,← integral d m b,e]

lemma change_det (d : Regular L h) (m : Minima L x y z) (e : Rows L Y) :
    (L.index:ℤ)^3 * det (convertMat L.index x y z Y) = det Y * (triple x y z)^2 := by
  rw [← scale_det,integral d m e]
  unfold act
  rw [det_mult,cof_det]

def bounded (R : ℕ) (Y : Mat) := ∀ i, ht (tr Y i) ≤ R

lemma cof_bound (a : bounded R Y) (x y : V) :
    ht (mult Y (cross3 x y)) ≤ 6*ht x*ht y*R := by
  rw [map_cross,ht_le]
  have g (i : Fin 3) := (volume x y (tr Y i)).trans (Nat.mul_le_mul_left _ (a i))
  exact ⟨g 0,g 1,g 2⟩

lemma scale_bound {a b c H I : ℕ} (p : 0 < I) (u : a*b*c ≤ 27*I) (q : I*H ≤ 6*b*c*R) :
    H*a ≤ 162*R := by
  apply le_of_mul_le_mul_left _ p
  calc
    _ = I*H*a := by ring
    _ ≤ 6*b*c*R*a := Nat.mul_le_mul_right _ q
    _ = a*b*c*(6*R) := by ring
    _ ≤ 27*I*(6*R) := Nat.mul_le_mul_right _ u
    _ = _ := by ring

lemma change_bound (d : Regular L h) (m : Minima L x y z) (e : Rows L Y) (a : bounded R Y) :
    ∀ i, ht (convertMat L.index x y z Y i) * ht (![x,y,z] i) ≤ 162*R := by
  intro i
  have g := congrArg ht (congrFun (integral d m e) i)
  rw [ht_scale,Int.natAbs_natCast] at g
  have p := m.product d.idx
  rcases cases3 i with rfl|rfl|rfl
  · exact scale_bound d.idx p (g.le.trans (cof_bound a y z))
  · exact scale_bound d.idx (show ht y*ht z*ht x ≤ 27*L.index by linarith)
      (g.le.trans (cof_bound a z x))
  exact scale_bound d.idx (show ht z*ht x*ht y ≤ 27*L.index by linarith)
    (g.le.trans (cof_bound a x y))

end
end Heal.Split.Count

/-! ## Distort -/

namespace Heal.Split.Count
open Action Finset
noncomputable section

variable {L : Lat} {x y z : V} {h : ℕ} {Y : Mat}

lemma Minima.ratio (m : Minima L x y z) (d : Regular L h) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 162 ∧ (triple x y z).natAbs = L.index * j := by
  have b := Int.natAbs_dvd_natAbs.mpr (d.dvd m.first m.second m.third)
  rw [Int.natAbs_natCast] at b
  obtain ⟨j,u⟩ := b
  have g := Int.natAbs_pos.mpr m.full
  rw [u] at g
  refine ⟨j,Nat.pos_of_mul_pos_left g,?_,u⟩
  apply le_of_mul_le_mul_left _ d.idx
  rw [← u]
  exact (volume x y z).trans (by linarith [m.product d.idx])

lemma Minima.lower (m : Minima L x y z) (d : Regular L h) :
    L.index ≤ 6*ht x*ht y*ht z := by
  obtain ⟨j,u,_,e⟩ := m.ratio d
  exact (Nat.le_mul_of_pos_right _ u).trans (e.ge.trans (volume ..))

lemma distort (d : Regular L h) (m : Minima L x y z) (e : Rows L Y) (v : det Y ≠ 0) :
    let n := (det (convertMat L.index x y z Y)).natAbs
    0<n ∧ ∃ k : ℕ, k ≤ 26244 ∧ L.index*n = (det Y).natAbs * k := by
  obtain ⟨j,b,c,f⟩ := m.ratio d
  have q := congrArg Int.natAbs (change_det d m e)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,f] at q
  have g : L.index*(det (convertMat L.index x y z Y)).natAbs = (det Y).natAbs * j^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos d.idx 2)
    calc
      _ = L.index^3 * (det (convertMat L.index x y z Y)).natAbs := by ring
      _ = _ := q
      _ = _ := by ring
  have z := Nat.mul_pos (Int.natAbs_pos.mpr v) (pow_pos b 2)
  rw [← g] at z
  exact ⟨Nat.pos_of_mul_pos_left z,j^2,Nat.pow_le_pow_left c 2,g⟩

end
end Heal.Split.Count

/-! ## Sigma -/

namespace Heal.Split.Count
open Finset
open scoped Classical
noncomputable section

theorem sigma_mul {d n k : ℕ} (h : d ∣ n*k) (u : 0<n) (v : 0<k) :
    sigma d ≤ k*sigma n := by
  have b (a : ℕ) (e : a ∈ d.divisors) :
      ∃ t : ℕ × ℕ, t ∈ n.divisors ×ˢ Icc 1 k ∧ t.1*t.2=a := by
    obtain ⟨i,j,r,s,t⟩ := Nat.dvd_mul.mp ((Nat.mem_divisors.mp e).1.trans h)
    have p := Nat.pos_of_mem_divisors e
    rw [← t] at p
    exact ⟨(i,j),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨r,u.ne'⟩,mem_Icc.mpr
      ⟨Nat.pos_of_mul_pos_left p,Nat.le_of_dvd v s⟩⟩,t⟩
  choose! f m g using b
  have inj : Set.InjOn f d.divisors := by
    intro i r j t e
    rw [← g i r,← g j t,e]
  calc
    _ ≤ ∑ a ∈ d.divisors, (1:ℝ)/(f a).1 := by
      apply sum_le_sum
      intro a e
      have q := (mem_product.mp (m _ e))
      have i := Nat.pos_of_mem_divisors q.1
      have j : (f a).1 ≤ a := (Nat.le_mul_of_pos_right _ (mem_Icc.mp q.2).1).trans_eq (g _ e)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast j)
    _ = ∑ t ∈ d.divisors.image f, (1:ℝ)/t.1 := by rw [sum_image inj]
    _ ≤ ∑ t ∈ n.divisors ×ˢ Icc 1 k, (1:ℝ)/t.1 := sum_le_sum_of_subset_of_nonneg
        (image_subset_iff.mpr m) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [sum_product,sigma,mul_sum]
      simp [Nat.card_Icc]

end
end Heal.Split.Count

/-! ## Radial -/

namespace Heal.Split.Count
open Action Finset
noncomputable section

def rad (R : ℕ) (x : V) := 26244 * R / ht x
variable {L : Lat} {x y z : V} {h R : ℕ}

lemma radii (d : Regular L h) (m : Minima L x y z) (R : ℕ) :
    rad R y ≤ rad R x ∧ rad R z ≤ rad R y ∧
    rad R x*rad R y*rad R z*L.index ≤ 6*(26244*R)^3 := by
  have p := ht_pos.mpr m.nz
  have q := p.trans_le m.xy
  refine ⟨Nat.div_le_div_left m.xy p,Nat.div_le_div_left m.yz q,?_⟩
  have b (a : V) : rad R a * ht a ≤ 26244 * R := Nat.div_mul_le_self .. 
  calc
    _ ≤ rad R x * rad R y * rad R z * (6*ht x*ht y*ht z) :=
      Nat.mul_le_mul_left _ (m.lower d)
    _ = 6*((rad R x*ht x)*(rad R y*ht y)*(rad R z*ht z)) := by ring
    _ ≤ 6*(26244*R*(26244*R)*(26244*R)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (b x) (b y)) (b z))
    _ = _ := by ring

lemma fits_box {Y : Mat} (d : Regular L h) (m : Minima L x y z)
    (e : Rows L Y) (a : bounded R Y) :
    let Z := convertMat L.index x y z Y
    ht (Z 0) ≤ rad R x ∧ ht (Z 1) ≤ rad R y ∧ ht (Z 2) ≤ rad R z := by
  have p := ht_pos.mpr m.nz
  have q := p.trans_le m.xy
  have r := q.trans_le m.yz
  have f (i : Fin 3) := (change_bound d m e a i).trans
    (Nat.mul_le_mul_right R (show 162 ≤ 26244 by decide))
  exact ⟨(Nat.le_div_iff_mul_le p).mpr (f 0),(Nat.le_div_iff_mul_le q).mpr (f 1),
    (Nat.le_div_iff_mul_le r).mpr (f 2)⟩

lemma fits_det {Y : Mat} (d : Regular L h) (m : Minima L x y z) (c : ht z ≤ h)
    (e : Rows L Y) (v : det Y ≠ 0) (w : (det Y).natAbs*h ≤ R) :
    (det (convertMat L.index x y z Y)).natAbs ≤ rad R y := by
  obtain ⟨_,k,b,g⟩ := distort d m e v
  apply (Nat.le_div_iff_mul_le ((ht_pos.mpr m.nz).trans_le m.xy)).mpr
  have l := (Nat.le_mul_of_pos_left _ d.idx).trans_eq g
  exact (Nat.mul_le_mul l (m.yz.trans c)).trans ((show (det Y).natAbs*k*h=k*((det Y).natAbs*h)
    by ring).le.trans (Nat.mul_le_mul b w))

end
end Heal.Split.Count

/-! ## Transfer -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

def latticeConstant : ℝ := 1135296 * 6^2 * 26244^7

lemma transferred {A B C R I : ℕ} {t u : ℤ} {T : Finset Mat} (h : Window A B C u T)
    (b : A*B*C*I ≤ 6*(26244*R)^3) (q : sigma u.natAbs ≤ 26244*sigma t.natAbs) :
    (T.card:ℝ)*(I:ℝ)^2 ≤ latticeConstant*(R:ℝ)^6*sigma t.natAbs := by
  have v : (A:ℝ)*B*C*I ≤ 6*(26244*(R:ℝ))^3 := by exact_mod_cast b
  calc
    _ ≤ 1135296*((A:ℝ)*B*C)^2*sigma u.natAbs*(I:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (det_count h) (by positivity)
    _ = 1135296*((A:ℝ)*B*C*I)^2*sigma u.natAbs := by ring
    _ ≤ 1135296*(6*(26244*(R:ℝ))^3)^2*(26244*sigma t.natAbs) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v 2)
        (by norm_num)) q (sigma_nn _) (by positivity)
    _ = _ := by unfold latticeConstant;ring

theorem lattice_count {L : Lat} {h R : ℕ} {T : Finset Mat} {t : ℤ}
    (d : Regular L h) (n : t ≠ 0) (small : t.natAbs*h ≤ R)
    (e : ∀ Y ∈ T, Rows L Y) (b : ∀ Y ∈ T, bounded R Y) (f : ∀ Y ∈ T, det Y=t) :
    (T.card:ℝ)*(L.index:ℝ)^2 ≤ latticeConstant*(R:ℝ)^6*sigma t.natAbs := by
  rcases eq_empty_or_nonempty T with rfl|⟨Y,w⟩
  · rw [card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by unfold latticeConstant;positivity) (sigma_nn _)
  obtain ⟨x,y,z,m,c⟩ := minima d.full d.pos
  obtain ⟨a,o,j⟩ := radii d m R
  let F := convertMat L.index x y z
  have v : det Y ≠ 0 := by rw [f Y w];exact n
  have l : (det Y).natAbs*h ≤ R := by rw [f Y w];exact small
  have u : ∀ Z ∈ T.image F, det Z = det (F Y) := by
    intro Z r
    obtain ⟨X,p,rfl⟩ := mem_image.mp r
    have q := d.idx
    apply mul_left_cancel₀ (show (L.index:ℤ)^3 ≠ 0 by positivity)
    unfold F
    rw [change_det d m (e _ p),change_det d m (e _ w),f _ p,f _ w]
  have zf (Z : Mat) (g : Z ∈ T.image F) :
      ht (Z 0) ≤ rad R x ∧ ht (Z 1) ≤ rad R y ∧ ht (Z 2) ≤ rad R z := by
    obtain ⟨X,p,rfl⟩ := mem_image.mp g
    exact fits_box d m (e X p) (b X p)
  obtain ⟨pos,k,p,eq⟩ := distort d m (e Y w) v
  have q : sigma (det (F Y)).natAbs ≤ 26244*sigma t.natAbs := by
    rw [f _ w] at eq
    have kpos : k>0 := Nat.pos_of_mul_pos_left (show 0 < t.natAbs*k by rw [← eq];exact Nat.mul_pos d.idx pos)
    exact (sigma_mul (show (det (F Y)).natAbs ∣ t.natAbs*k by rw [← eq];exact dvd_mul_left _ _)
      (Int.natAbs_pos.mpr n) kpos).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast p) (sigma_nn _))
  have inj : Set.InjOn F T := fun _ i _ k => change_inj d m (e _ i) (e _ k)
  rw [← card_image_of_injOn inj]
  exact transferred ⟨a,o,Int.natAbs_pos.mp pos,fits_det d m c (e Y w) v l,u,
    fun _ r => (zf _ r).1,fun _ r => (zf _ r).2.1,fun _ r => (zf _ r).2.2⟩ j q

end
end Heal.Split.Count

/-! ## Branch -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

def inBox (N : ℕ) (Y : Mat) := ∀ i, Project.Box N (Y i)

lemma inBox.bound {N : ℕ} {Y : Mat} (b : inBox N Y) : bounded (2*N) Y := by
  have r := b 0
  have s := b 1
  have t := b 2
  unfold Project.Box at r s t
  intro i
  rcases cases3 i with rfl|rfl|rfl <;> rw [ht_le] <;> simp [tr] <;> omega

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r)
    {p : Row (Point (ZMod r))} (w : s.Noise) {T : Finset Mat} {N : ℕ}

set_option maxHeartbeats 600000 in
theorem nonzero_branch (u : nz (xs p)) (v : nz (ys p)) (size : s.L*s.h ≤ 4*N)
    (b : ∀ Y ∈ T, inBox N Y) (e : ∀ Y ∈ T, modFrame s.h Y ∈ Action.orbit (modFrame s.h (s.matrix t p w)))
    (a : ∀ Y ∈ T, 2*|det Y| ≤ (s.L:ℤ)) (z : ∀ Y ∈ T, det Y ≠ 0) :
    let X := s.matrix t p w
    let D := s.signed (s.J t p w)
    (T.Nonempty → s.refined t p w ∧ D ≠ 0) ∧
    (T.card:ℝ)*((s.D₂ X:ℝ)*D₃ s X)^2 ≤ latticeConstant*((2:ℝ)*N)^6*sigma D.natAbs := by
  have f (Y : Mat) (y : Y ∈ T) := restrict_orbit s t w Y u v (a Y y) (e Y y)
  have g (Y : Mat) (y : Y ∈ T) : s.signed (s.J t p w) ≠ 0 := by
    rw [← (f Y y).1]
    exact z _ y
  refine ⟨fun ⟨Y,y⟩ => ⟨(f Y y).2,g Y y⟩,?_⟩
  rcases eq_empty_or_nonempty T with rfl|⟨Y,y⟩
  · rw [card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by unfold latticeConstant;positivity) (sigma_nn _)
  have n := good_source s t (s.realizes t p w) u v
  have q : (s.signed (s.J t p w)).natAbs*s.h ≤ 2*N := by
    rw [← (f Y y).1]
    have c : 2*(det Y).natAbs ≤ s.L := by
      have d := a Y y
      rw [← Int.natCast_natAbs] at d
      exact_mod_cast d
    have l := (Nat.mul_le_mul_right s.h c).trans size
    rw [mul_assoc] at l
    omega
  have k := lattice_count (T:=T) (regular s n) (g Y y) q
    (fun X x => orbit_rows s ((orbit_iff s _ _).mp (e X x)))
    (fun X x => (b X x).bound) (fun X x => (f X x).1)
  rw [lattice_index s _ n,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at k
  exact k

end
end Heal.Split.Count

/-! ## SeparationQ -/

namespace Heal.Split.Count
open Action
open scoped Classical
noncomputable section

variable {L : Lat} {a b n w : V} {h D q : ℕ}

lemma index_factor (d : Regular L h) (i : L.index = D*h) (p : Prim n)
    (u : belongs L a) (v : belongs L b) {k : ℤ} (f : cross3 a b = scaleCol k n) :
    (D:ℤ) ∣ k := by
  obtain ⟨x,y,z,e⟩ := p
  have c := d.dvd u v (d.full ⟨x,y,z⟩)
  have g : triple a b (scaleCol (h:ℤ) ⟨x,y,z⟩) = k*h := by
    rw [triple,f]
    simp only [dot,scaleCol]
    linear_combination k*h*e
  rw [i,Nat.cast_mul,g] at c
  exact (mul_dvd_mul_iff_right (by exact_mod_cast d.pos.ne' : (h:ℤ) ≠ 0)).mp c

lemma normal_mod {K : Type} [CommRing K] {a b w : Col K} (u : dot w a=0) (v : dot w b=0) :
    parallel w (cross3 a b) := by
  unfold dot at u v
  simp only [parallel,dep,cross3]
  refine ⟨⟨?_,?_⟩,?_⟩
  · linear_combination a.v*v - b.v*u
  · linear_combination b.u*u - a.u*v
  linear_combination a.a*v - b.a*u

lemma extra_factor [Fact q.Prime] (e : ¬ parallel (cast q w) (cast q n))
    (s : (q:ℤ) ∣ dot w a) (t : (q:ℤ) ∣ dot w b)
    {k : ℤ} (f : cross3 a b = scaleCol k n) : (q:ℤ) ∣ k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,dot_cast] at s t
  have g : cross3 (cast q a) (cast q b) = scaleCol (k:ZMod q) (cast q n) := by
    have j := congrArg (cast q) f
    simpa [cross3,cast,scaleCol] using j
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra h
  apply e
  have l := normal_mod s t
  rw [g] at l
  obtain ⟨⟨r,u⟩,v⟩ := l
  simp only [scaleCol] at r u v
  refine ⟨⟨?_,?_⟩,?_⟩
  all_goals apply (mul_eq_zero.mp (show (k:ZMod q)*_=0 from ?_)).resolve_left h
  · linear_combination r
  · linear_combination u
  linear_combination v

def Cut (q : ℕ) (w a : V) := (q:ℤ) ∣ dot w a
def Transverse (q : ℕ) (w n : V) := q=1 ∨ (q.Prime ∧ ¬parallel (cast q w) (cast q n))
theorem area_separation (d : Regular L h) (i : L.index = D*h) (p : Prim n)
    (c : q.Coprime D) (l : Transverse q w n)
    (u : belongs L a) (v : belongs L b) (s : Cut q w a) (t : Cut q w b)
    (r : dot n a=0) (j : dot n b=0) (e : ¬ parallel a b) :
    q*D*ht n ≤ ht (cross3 a b) := by
  obtain ⟨k,f⟩ := multiple p (normal r j)
  have g : (q:ℤ) ∣ k := by
    rcases l with l|⟨pr,y⟩
    · simp [l]
    letI : Fact q.Prime := ⟨pr⟩
    exact extra_factor y s t f
  have z : k ≠ 0 := by
    intro o
    apply e
    rw [← zero_cross,f,o]
    simp [scaleCol,zero]
  have m : ((q*D:ℕ):ℤ) ∣ k := by
    rw [Nat.cast_mul]
    exact c.isCoprime.mul_dvd g (index_factor d i p u v f)
  have o := Int.natAbs_dvd_natAbs.mpr m
  rw [Int.natAbs_natCast] at o
  rw [f,ht_scale]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Int.natAbs_pos.mpr z) o)

end
end Heal.Split.Count

/-! ## PlaneCount -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

def collection (T : Finset Mat) :=
  (T ×ˢ (univ : Finset (Fin 3))).image (fun y => tr y.1 y.2)

lemma row_mem {T : Finset Mat} {X : Mat} (e : X ∈ T) (i : Fin 3) : tr X i ∈ collection T :=
  mem_image.mpr ⟨(X,i),mem_product.mpr ⟨e,mem_univ _⟩,rfl⟩

lemma cube (T : Finset Mat) : T.card ≤ (collection T).card^3 := by
  let S := collection T
  let g (X : Mat) := (tr X 0,tr X 1,tr X 2)
  have i : Function.Injective g := by
    intro X Y e
    obtain ⟨a,l⟩ := Prod.mk.inj e
    obtain ⟨b,c⟩ := Prod.mk.inj l
    have m : tr X = tr Y := by
      funext j
      rcases cases3 j with rfl|rfl|rfl
      · exact a
      · exact b
      exact c
    simpa only [tr_tr] using congrArg tr m
  have b : T.image g ⊆ S ×ˢ S ×ˢ S :=
    image_subset_iff.mpr fun _ t => mem_product.mpr ⟨row_mem t 0,mem_product.mpr ⟨row_mem t 1,row_mem t 2⟩⟩
  rw [← card_image_of_injective T i]
  apply (card_le_card b).trans_eq
  rw [card_product,card_product]
  unfold S
  ring

def RankTwo (X : Mat) := ∃ i j, ¬ parallel (tr X i) (tr X j)
def kills (n : V) (X : Mat) := ∀ i, dot n (tr X i) = 0
def cuts (q : ℕ) (w : V) (X : Mat) := ∀ i, Cut q w (tr X i)

theorem plane_count {L : Lat} {h D R q : ℕ} {n w : V} {T : Finset Mat}
    (d : Regular L h) (i : L.index = D*h) (p : Prim n) (c : q.Coprime D) (l : Transverse q w n)
    (u : ∀ X ∈ T, Rows L X) (b : ∀ X ∈ T, bounded R X)
    (e : ∀ X ∈ T, kills n X) (a : ∀ X ∈ T, cuts q w X) (r : ∀ X ∈ T, RankTwo X) :
    T.card * (q*D*ht n)^3 ≤ (18*R^2)^3 := by
  rcases eq_empty_or_nonempty T with rfl|⟨X,k⟩
  · simp
  obtain ⟨j,m,v⟩ := r X k
  let Γ (y : V) := belongs L y ∧ Cut q w y ∧ dot n y=0
  have z (y : V) (g : y ∈ collection T) : Γ y ∧ ht y ≤ R := by
    obtain ⟨⟨Y,f⟩,o,rfl⟩ := mem_image.mp g
    have x := (mem_product.mp o).1
    exact ⟨⟨u _ x f,a _ x f,e _ x f⟩,b _ x f⟩
  have t : (collection T).card * (q*D*ht n) ≤ 18*R^2 := by
    refine plane (nonzero p) (fun y f => (z y f).2) Γ ?_ (fun _ y => y.2.2) ?_
      (z _ (row_mem k j)).1 (z _ (row_mem k m)).1 (b _ k j) (b _ k m) v
    · intro y f y' f'
      obtain ⟨g,w₁,v₁⟩ := (z y f).1
      obtain ⟨g',w₂,v₂⟩ := (z y' f').1
      exact ⟨g.sub g',by rw [Cut,dot_sub];exact dvd_sub w₁ w₂,by rw [dot_sub,v₁,v₂,sub_self]⟩
    exact fun _ a _ g => area_separation d i p c l a.1 g.1 a.2.1 g.2.1 a.2.2 g.2.2
  exact (Nat.mul_le_mul_right _ (cube T)).trans
    (by rw [← mul_pow];exact Nat.pow_le_pow_left t 3)

end
end Heal.Split.Count

/-! ## Sing -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section
variable {N : ℕ} {Y : Mat} {n : V}

lemma separated_cols (b : inBox N Y) (v : Function.Injective Y) {i j : Fin 3} (e : i ≠ j) :
    ¬ parallel (Y i) (Y j) :=
  fun p => e (v ((b i).1.eq_of_parallel (b j).1 (b i).positive (b j).positive p))

lemma rank_two (b : inBox N Y) (v : Function.Injective Y) : RankTwo Y := by
  by_contra! e
  unfold RankTwo at e
  push_neg at e
  apply separated_cols b v (by decide : (0:Fin 3) ≠ 1)
  have a := (e 0 1).1.1
  have c := (e 0 2).1.1
  have d := (e 1 2).1.1
  simp [tr] at a c d
  exact ⟨⟨by linear_combination a,by linear_combination c⟩,by linear_combination d⟩

lemma kills_eq : kills n Y ↔ mult Y n = zero := by
  have u : mult Y n = ⟨dot n (tr Y 0),dot n (tr Y 1),dot n (tr Y 2)⟩ := by
    apply col_ext <;> simp [tr,mult,dot] <;> ring
  rw [u]
  constructor
  · exact fun f => col_ext (f 0) (f 1) (f 2)
  intro e i
  rcases cases3 i with rfl|rfl|rfl
  · exact congrArg Col.a e
  · exact congrArg Col.u e
  exact congrArg Col.v e

lemma kill_parallel (r : RankTwo Y) {m : V} (u : kills n Y) (v : kills m Y) : parallel n m := by
  obtain ⟨i,j,e⟩ := r
  exact through (mt zero_cross.mp e) (flip (normal (u i) (u j))) (flip (normal (v i) (v j)))

set_option maxHeartbeats 900000 in
lemma all_triples (d : det Y=0) (i j k : Fin 3) :
    triple (tr Y i) (tr Y j) (tr Y k) = 0 := by
  have f := (det_tr Y).trans d
  generalize tr Y = X at f ⊢
  simp only [det,alt] at f
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    rcases cases3 k with rfl|rfl|rfl <;> simp only [triple,dot,cross3] <;> linarith

theorem kernel_vector {R : ℕ} (b : bounded R Y) (r : RankTwo Y) (d : det Y=0) :
    ∃ n : V, Prim n ∧ kills n Y ∧ ht n ≤ 2*R^2 ∧
      ∀ m, Prim m → kills m Y → m=n ∨ m=scaleCol (-1) n := by
  obtain ⟨i,j,v⟩ := r
  have g := mt zero_cross.mp v
  obtain ⟨p,a,e⟩ := unit_ok g
  have u : kills (unitVec (cross3 (tr Y i) (tr Y j))) Y := by
    intro k
    have f := all_triples d i j k
    rw [triple,e] at f
    apply (mul_eq_zero.mp (show (content (cross3 (tr Y i) (tr Y j)):ℤ)*_=0 from ?_)).resolve_left
      (by positivity)
    simp only [dot,scaleCol] at f ⊢
    linear_combination f
  refine ⟨_,p,u,?_,fun m q w => pair p q (kill_parallel ⟨i,j,v⟩ u w)⟩
  have l := (Nat.le_mul_of_pos_left _ a).trans_eq (height_eq g)
  exact l.trans ((ht_cross ..).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 (b i)) (b j)).trans_eq
    (by ring)))

end
end Heal.Split.Count

/-! ## Kernel -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section
variable {N : ℕ} {X Y : Mat} {n : V}

lemma two_zero {x y : V} {a b : ℤ} (h : ¬parallel x y)
    (e : x.a*a+y.a*b=0) (f : x.u*a+y.u*b=0) (g : x.v*a+y.v*b=0) : a=0 ∧ b=0 := by
  have r : a=0 := by
    by_contra s
    apply h
    refine ⟨⟨?_,?_⟩,?_⟩
    all_goals apply (mul_eq_zero.mp (show a*_ = 0 from ?_)).resolve_left s
    · linear_combination y.u*e - y.a*f
    · linear_combination y.v*e - y.a*g
    linear_combination y.v*f - y.u*g
  refine ⟨r,?_⟩
  by_contra s
  apply h
  refine ⟨⟨?_,?_⟩,?_⟩
  all_goals apply (mul_eq_zero.mp (show b*_ = 0 from ?_)).resolve_left s
  · linear_combination x.a*f - x.u*e
  · linear_combination x.a*g - x.v*e
  linear_combination x.u*g - x.v*f

lemma support (b : inBox N Y) (v : Function.Injective Y) (p : Prim n) (l : kills n Y) :
    n.a ≠ 0 ∧ n.u ≠ 0 ∧ n.v ≠ 0 := by
  have e := kills_eq.mp l
  simp only [mult,zero,Col.mk.injEq] at e
  refine ⟨?_,?_,?_⟩ <;> intro t <;> simp only [t,mul_zero,zero_add,add_zero] at e
  · obtain ⟨d,g⟩ := two_zero (separated_cols b v (by decide : (1:Fin 3) ≠ 2)) e.1 e.2.1 e.2.2
    exact nonzero p (col_ext t d g)
  · obtain ⟨d,g⟩ := two_zero (separated_cols b v (by decide : (0:Fin 3) ≠ 2)) e.1 e.2.1 e.2.2
    exact nonzero p (col_ext d t g)
  obtain ⟨d,g⟩ := two_zero (separated_cols b v (by decide : (0:Fin 3) ≠ 1)) e.1 e.2.1 e.2.2
  exact nonzero p (col_ext d g t)

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)
lemma mod_kernel (g : modFrame s.h Y ∈ Action.orbit (modFrame s.h X)) (k : kills n Y) :
    mult (modFrame s.h X) (cast s.h n) = ⟨0,0,0⟩ := by
  obtain ⟨G,m⟩ := (mem_orbit ..).mp g
  apply mul_inj G
  rw [← assoc,m]
  change mult (fun i => cast s.h (Y i)) (cast s.h n) = _
  rw [← shift_cast,kills_eq.mp k]
  simp [zero,cast,mult]

omit hr in
lemma singular_weight (e : s.Orbit X Y) (d : det Y = 0) : D₃ s X = s.h := by
  have l := Params.Orbit.determinant s e
  rw [d,sub_zero] at l
  have q (j : Place) : rankTwo (place s j) X = place s j := by
    have t : (place s j:ℤ) ∣ det X := dvd_trans (by exact_mod_cast place_dvd s j) l
    exact if_pos ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr t)
  rw [D₃]
  simp only [q,place_prod]

theorem equation21 (b : inBox N Y) (v : Function.Injective Y) (d : det Y=0)
    (e : modFrame s.h Y ∈ Action.orbit (modFrame s.h X)) :
    D₃ s X=s.h ∧ ∃ n : V, Prim n ∧ kills n Y ∧ ht n ≤ 8*N^2 ∧
      (n.a ≠ 0 ∧ n.u ≠ 0 ∧ n.v ≠ 0) ∧ mult (modFrame s.h X) (cast s.h n) = ⟨0,0,0⟩ ∧
      ∀ m, Prim m → kills m Y → m=n ∨ m=scaleCol (-1) n := by
  obtain ⟨n,p,g,l,u⟩ := kernel_vector b.bound (rank_two b v) d
  exact ⟨singular_weight s ((orbit_iff s _ _).mp e) d,n,p,g,l.trans_eq (by ring),
    support b v p g,mod_kernel s e g,u⟩

end
end Heal.Split.Count

/-! ## Zeros -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) {X : Mat}
    {N q : ℕ} {T : Finset Mat} {n w : V}

omit hr in
lemma rank_dvd : s.D₂ X ∣ s.h := by
  rw [D₂_prod,← place_prod]
  apply prod_dvd_prod_of_dvd
  intro j _
  unfold rankWeight
  split <;> simp

theorem singular_count (g : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩)
    (p : Prim n) (c : q.Coprime s.h) (l : Transverse q w n)
    (b : ∀ Y ∈ T, inBox N Y) (v : ∀ Y ∈ T, Function.Injective Y)
    (e : ∀ Y ∈ T, modFrame s.h Y ∈ Action.orbit (modFrame s.h X))
    (z : ∀ Y ∈ T, det Y=0) (k : ∀ Y ∈ T, kills n Y) (a : ∀ Y ∈ T, cuts q w Y) :
    T.card * (q*s.D₂ X*ht n)^3 ≤ (72*N^2)^3 := by
  rcases eq_empty_or_nonempty T with rfl|⟨Y,y⟩
  · simp
  have u (Z : Mat) (i : Z ∈ T) := (orbit_iff s _ _).mp (e Z i)
  have i := lattice_index s X g
  rw [singular_weight s (u _ y) (z _ y)] at i
  exact (plane_count (regular s g) i p (c.of_dvd_right (rank_dvd s)) l
    (fun _ t => orbit_rows s (u _ t)) (fun _ t => (b _ t).bound) k a
    (fun _ t => rank_two (b _ t) (v _ t))).trans_eq (by ring)

theorem singular_plain (g : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩)
    (p : Prim n) (b : ∀ Y ∈ T, inBox N Y) (v : ∀ Y ∈ T, Function.Injective Y)
    (e : ∀ Y ∈ T, modFrame s.h Y ∈ Action.orbit (modFrame s.h X))
    (z : ∀ Y ∈ T, det Y=0) (k : ∀ Y ∈ T, kills n Y) :
    T.card * (s.D₂ X*ht n)^3 ≤ (72*N^2)^3 := by
  simpa only [one_mul] using singular_count s g p (q:=1) (w:=zero)
    (by simp) (Or.inl rfl) b v e z k (fun _ _ _ => by simp [Cut])

end
end Heal.Split.Count

/-! ## Cut -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

def delta (i j : Fin 3) : V :=
  coords.symm fun k => (if i=k then (1:ℤ) else 0) - (if j=k then 1 else 0)

lemma last_coord (x : V) : ![x.a,x.u,x.v] 2 = x.v := rfl
lemma delta_dot (i j : Fin 3) (x : V) : dot (delta i j) x = coords x i - coords x j := by
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    simp [delta,dot,coords,last_coord,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] <;> ring

lemma cut_columns {q : ℕ} {i j : Fin 3} {Y : Mat} :
    cuts q (delta i j) Y ↔ cast q (Y i) = cast q (Y j) := by
  have a (i : Fin 3) : coords (tr Y 0) i = (Y i).a ∧ coords (tr Y 1) i = (Y i).u ∧
      coords (tr Y 2) i = (Y i).v := by rcases cases3 i with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  simp only [cuts,Cut,delta_dot,← ZMod.intCast_eq_intCast_iff_dvd_sub,cast,Col.mk.injEq]
  constructor
  · intro h
    have p := h 0
    have r := h 1
    have s := h 2
    rw [(a i).1,(a j).1] at p
    rw [(a i).2.1,(a j).2.1] at r
    rw [(a i).2.2,(a j).2.2] at s
    exact ⟨p.symm,r.symm,s.symm⟩
  rintro ⟨u,v,w⟩ k
  rcases cases3 k with rfl|rfl|rfl
  · rw [(a i).1,(a j).1];exact u.symm
  · rw [(a i).2.1,(a j).2.1];exact v.symm
  rw [(a i).2.2,(a j).2.2];exact w.symm

lemma dot_flip {K : Type} [CommRing K] (x y : Col K) : dot x y = dot y x := by
  unfold dot;ring

variable {q : ℕ} [Fact q.Prime] {i j k : Fin 3} {n : V}

lemma delta_transfer (l : i ≠ j) (e : parallel (cast q (delta i j)) (cast q n))
    (x : V) (v : coords x i = coords x j) : (q:ℤ) ∣ dot n x := by
  let w := coords.symm (fun u => if u=i then 1 else 0)
  have a : dot (delta i j) w = 1 := by rw [delta_dot];simp [w,l.symm]
  have g : cast q (delta i j) ≠ ⟨0,0,0⟩ := by
    intro t
    have y := dot_cast q (delta i j) w
    rw [a,t] at y
    simp [dot] at y
  have r : dot (delta i j) x = 0 := by rw [delta_dot,v,sub_self]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,dot_cast,dot_flip]
  apply line_zero g e
  rw [dot_flip,← dot_cast,r,Int.cast_zero]

lemma exceptional (l : i ≠ j) (a : i ≠ k) (b : j ≠ k)
    (e : parallel (cast q (delta i j)) (cast q n)) :
    (q:ℤ) ∣ n.a+n.u+n.v ∧ (q:ℤ) ∣ coords n k := by
  constructor
  · simpa only [dot,mul_one] using delta_transfer l e ⟨1,1,1⟩
      (by rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> rfl)
  let x := coords.symm (fun u => if u=k then 1 else 0)
  have t := delta_transfer l e x (by simp [x,a,b])
  have z : dot n x = coords n k := by
    rcases cases3 k with rfl|rfl|rfl <;> simp [dot,x,coords,last_coord,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  rwa [z] at t

end
end Heal.Split.Count

/-! ## Normalize -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) {X : Mat}
    {N q : ℕ} {T : Finset Mat} {n w : V}

theorem equation22_count (g : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩)
    (p : Prim n) (c : q.Coprime s.h) (l : Transverse q w n)
    (b : ∀ Y ∈ T, inBox N Y) (v : ∀ Y ∈ T, Function.Injective Y)
    (e : ∀ Y ∈ T, modFrame s.h Y ∈ Action.orbit (modFrame s.h X))
    (z : ∀ Y ∈ T, det Y=0) (k : ∀ Y ∈ T, kills n Y) (a : ∀ Y ∈ T, cuts q w Y) :
    T.card*s.h^6*(q*ht n)^3 ≤ 4^8*(72*N^2)^3*(Action.orbit (modFrame s.h X)).card := by
  rcases eq_empty_or_nonempty T with rfl|⟨Y,y⟩
  · simp
  have i := singular_count s g p c l b v e z k a
  have o := orbit_bound s X g
  rw [singular_weight s ((orbit_iff s _ _).mp (e Y y)) (z _ y)] at o
  apply le_of_mul_le_mul_right _ (pow_pos (regular s g).pos 2)
  let O := (Action.orbit (modFrame s.h X)).card
  calc
    _ = s.h^8 * (T.card*(q*ht n)^3) := by ring
    _ ≤ 4^8*s.D₂ X^3*s.h^2*O * (T.card*(q*ht n)^3) := Nat.mul_le_mul_right _ o
    _ = 4^8*(T.card*(q*s.D₂ X*ht n)^3)*O*s.h^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right O (Nat.mul_le_mul_left _ i))

lemma positive_weight (g : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩) :
    0 < s.D₂ X ∧ 0 < D₃ s X := by
  have t := (regular s g).idx
  rw [lattice_index s X g] at t
  exact ⟨Nat.pos_of_mul_pos_right t,Nat.pos_of_mul_pos_left t⟩

lemma normalized {A B h Z U : ℕ} {M : ℝ} (a : 0 < A) (b : 0 < B)
    (o : h^8 ≤ 4^8*A^3*B^2*Z) (i : (U:ℝ)*((A:ℝ)*B)^2 ≤ M) :
    (U:ℝ)*(h:ℝ)^8 ≤ 4^8*(A:ℝ)*M*Z := by
  have f : (h:ℝ)^8 ≤ 4^8*(A:ℝ)^3*(B:ℝ)^2*Z := by exact_mod_cast o
  apply le_of_mul_le_mul_right _ (show 0 < ((A:ℝ)*B)^2 by positivity)
  calc
    _ = (h:ℝ)^8 * (U*((A:ℝ)*B)^2) := by ring
    _ ≤ 4^8*(A:ℝ)^3*(B:ℝ)^2*Z * (U*((A:ℝ)*B)^2) := mul_le_mul_of_nonneg_right f (by positivity)
    _ ≤ 4^8*(A:ℝ)^3*(B:ℝ)^2*Z * M := mul_le_mul_of_nonneg_left i (by positivity)
    _ = _ := by ring

theorem nonzero_normalized (t : Code r) {p : Row (Point (ZMod r))} (w : s.Noise)
    (u : nz (xs p)) (v : nz (ys p)) (size : s.L*s.h ≤ 4*N)
    (b : ∀ Y ∈ T, inBox N Y) (e : ∀ Y ∈ T, modFrame s.h Y ∈ Action.orbit (modFrame s.h (s.matrix t p w)))
    (a : ∀ Y ∈ T, 2*|det Y| ≤ (s.L:ℤ)) (z : ∀ Y ∈ T, det Y ≠ 0) :
    let X := s.matrix t p w
    let D := s.signed (s.J t p w)
    (T.card:ℝ)*(s.h:ℝ)^8 ≤ 4^8*(s.D₂ X:ℝ)*
      (latticeConstant*((2:ℝ)*N)^6*sigma D.natAbs)*(Action.orbit (modFrame s.h X)).card := by
  obtain ⟨i,j⟩ := positive_weight s (good_source s t (s.realizes t p w) u v)
  exact normalized i j (source_bound s t w u v) (nonzero_branch s t w u v size b e a z).2

end
end Heal.Split.Count

/-! ## Residues -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) {X : Mat}
    {N q : ℕ} [hq : Fact q.Prime] {T : Finset Mat} {n : V}

lemma three_same (p : Prim n) :
    Transverse q (delta 0 1) n ∨ Transverse q (delta 0 2) n := by
  by_cases e : parallel (cast q (delta 0 1)) (cast q n)
  · right
    refine Or.inr ⟨hq.out,?_⟩
    intro f
    obtain ⟨u,v⟩ := exceptional (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)
      (by decide) e
    have z := (exceptional (by decide : (0:Fin 3) ≠ 2) (by decide : (0:Fin 3) ≠ 1)
      (by decide) f).2
    change (q:ℤ) ∣ n.v at v
    change (q:ℤ) ∣ n.u at z
    have g : (q:ℤ) ∣ n.a := by simpa using dvd_sub (dvd_sub u v) z
    obtain ⟨a,b,c,l⟩ := p
    have t : (q:ℤ) ∣ 1 := l ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right g a)
      (dvd_mul_of_dvd_right z b)) (dvd_mul_of_dvd_right v c)
    have h : q ∣ 1 := by exact_mod_cast t
    exact hq.out.ne_one (Nat.eq_one_of_dvd_one h)
  exact Or.inl (Or.inr ⟨hq.out,e⟩)

lemma exceptional_large {i j k : Fin 3}
    (l : i ≠ j) (a : i ≠ k) (b : j ≠ k) (e : ¬ Transverse q (delta i j) n)
    (m : n.a ≠ 0 ∧ n.u ≠ 0 ∧ n.v ≠ 0) :
    (q:ℤ) ∣ n.a+n.u+n.v ∧ (q:ℤ) ∣ coords n k ∧ q ≤ ht n := by
  have g : parallel (cast q (delta i j)) (cast q n) := by
    by_contra u
    exact e (Or.inr ⟨hq.out,u⟩)
  obtain ⟨u,v⟩ := exceptional l a b g
  have p : coords n k ≠ 0 ∧ (coords n k).natAbs ≤ ht n := by
    obtain ⟨d,r,t⟩ := ht_le.mp (le_refl (ht n))
    rcases cases3 k with rfl|rfl|rfl
    · exact ⟨m.1,d⟩
    · exact ⟨m.2.1,r⟩
    exact ⟨m.2.2,t⟩
  have w := Int.natAbs_dvd_natAbs.mpr v
  rw [Int.natAbs_natCast] at w
  exact ⟨u,v,(Nat.le_of_dvd (Int.natAbs_pos.mpr p.1) w).trans p.2⟩

omit hq in
theorem equal_count {i j : Fin 3} (g : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩)
    (p : Prim n) (c : q.Coprime s.h) (l : Transverse q (delta i j) n)
    (b : ∀ Y ∈ T, inBox N Y) (v : ∀ Y ∈ T, Function.Injective Y)
    (e : ∀ Y ∈ T, modFrame s.h Y ∈ Action.orbit (modFrame s.h X))
    (z : ∀ Y ∈ T, det Y=0) (k : ∀ Y ∈ T, kills n Y) (a : ∀ Y ∈ T, cast q (Y i) = cast q (Y j)) :
    T.card*s.h^6*(q*ht n)^3 ≤ 4^8*(72*N^2)^3*(Action.orbit (modFrame s.h X)).card :=
  equation22_count s g p c l b v e z k fun _ t => cut_columns.mpr (a _ t)

end
end Heal.Split.Count

/-! ## Threshold -/

namespace Heal.Split.Count
open Action Finset
open scoped Classical
noncomputable section
variable {r m : ℕ} {s : Params r}

theorem window_size (u : Uniform s m) (a : 23040^14 ≤ r) :
    s.L*s.h ≤ 4*Project.boxSide r m s.F := by
  have rp : 0<r := by have := s.large;omega
  have l : s.L ≤ 23040^7 * (r*m)^17 := by
    apply le_of_mul_le_mul_left _ rp
    apply (show r*s.L ≤ 23040^7*r*(r*m)^17 from u.modulus.2).trans_eq
    ring
  have g : s.L*s.h ≤ r^52 * s.F * m := by
    apply (Nat.mul_le_mul l u.modulus.2).trans
    rw [u.volume]
    calc
      _ = (23040^14*m^16)*(r^35*m^17*m) := by ring
      _ ≤ (r*r^16)*(r^35*m^17*m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul a (Nat.pow_le_pow_left u.le 16))
      _ = _ := by ring
  have v : (1:ℝ) ≤ m := by exact_mod_cast u.pos
  have t : (m:ℝ) ≤ (m:ℝ)^(4/3:ℝ) := Real.self_le_rpow_of_one_le v (by norm_num)
  apply g.trans
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  unfold Project.boxSide
  apply Nat.le_floor
  push_cast
  exact mul_le_mul_of_nonneg_left t (by positivity)

theorem at_scale [Fact r.Prime] (u : Uniform s m) (a : 23040^14 ≤ r)
    (t : Code r) {p : Row (Point (ZMod r))} (w : s.Noise) {T : Finset Mat}
    (x : nz (xs p)) (y : nz (ys p))
    (b : ∀ Y ∈ T, inBox (Project.boxSide r m s.F) Y)
    (e : ∀ Y ∈ T, modFrame s.h Y ∈ Action.orbit (modFrame s.h (s.matrix t p w)))
    (f : ∀ Y ∈ T, 2*|det Y| ≤ (s.L:ℤ)) (z : ∀ Y ∈ T, det Y ≠ 0) :
    let X := s.matrix t p w
    let D := s.signed (s.J t p w)
    (T.card:ℝ)*(s.h:ℝ)^8 ≤ 4^8*(s.D₂ X:ℝ)*
      (latticeConstant*((2:ℝ)*Project.boxSide r m s.F)^6*sigma D.natAbs)*
      (Action.orbit (modFrame s.h X)).card :=
  nonzero_normalized s t w x y (window_size u a) b e f z

end
end Heal.Split.Count

/-! ## Coloring -/

namespace Heal.Split.Select
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {d : ℕ}
def tint (f : α → Fin d) (i : Fin d) (y : Row α) := ∀ j, f (y j) = i

def painted (i : Fin d) (y : Row α) := univ.filter fun f : α → Fin d => tint f i y

lemma paint_count {y : Row α} (v : Function.Injective y) (i : Fin d) :
    (painted i y).card * d^3 ≤ Fintype.card (α → Fin d) := by
  let E (z : ↥(painted i y) × Row (Fin d)) (a : α) :=
    if a = y 0 then z.2 0 else if a = y 1 then z.2 1 else if a = y 2 then z.2 2 else z.1.val a
  have l (z : ↥(painted i y) × Row (Fin d)) (j : Fin 3) : E z (y j) = z.2 j := by
    have a := v.ne (by decide : (1:Fin 3) ≠ 0)
    have b := v.ne (by decide : (2:Fin 3) ≠ 0)
    have c := v.ne (by decide : (2:Fin 3) ≠ 1)
    rcases cases3 j with rfl|rfl|rfl <;> simp [E,a,b,c]
  have r : Function.Injective E := by
    intro z w e
    refine Prod.ext (Subtype.ext (funext fun a => ?_))
      (funext fun j => (l z j).symm.trans ((congrFun e (y j)).trans (l w j)))
    have n (j : Fin 3) : z.1.val (y j) = w.1.val (y j) :=
      ((mem_filter.mp z.1.property).2 j).trans ((mem_filter.mp w.1.property).2 j).symm
    by_cases a₀ : a=y 0
    · rw [a₀,n]
    by_cases a₁ : a=y 1
    · rw [a₁,n]
    by_cases a₂ : a=y 2
    · rw [a₂,n]
    simpa [E,a₀,a₁,a₂] using congrFun e a
  simpa only [Fintype.card_prod,Fintype.card_coe,Row,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective E r

def kept (f : α → Fin d) (i : Fin d) := univ.filter fun a => f a = i

def hit (B : Finset (Row α)) (f : α → Fin d) (i : Fin d) := B.filter (tint f i)

def survive (B : Finset (Row α)) (f : α → Fin d) (i : Fin d) :=
  kept f i \ (hit B f i).image (fun y => y 0)

lemma avoid (B : Finset (Row α)) (f : α → Fin d) (i : Fin d) :
    ∀ y ∈ B, ¬ ∀ j, y j ∈ survive B f i := by
  intro y h e
  have g : tint f i y := fun j => (mem_filter.mp (mem_sdiff.mp (e j)).1).2
  exact (mem_sdiff.mp (e 0)).2 (mem_image_of_mem _ (show y ∈ hit B f i from mem_filter.mpr ⟨h,g⟩))

lemma deletion (B : Finset (Row α)) (f : α → Fin d) (i : Fin d) :
    (kept f i).card ≤ (survive B f i).card + (hit B f i).card := by
  let T := (hit B f i).image fun y => y 0
  have l : kept f i ⊆ survive B f i ∪ T := by
    intro x h
    by_cases v : x ∈ T
    · exact mem_union_right _ v
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,v⟩)
  exact (card_le_card l).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

end
end Heal.Split.Select

/-! ## Prune -/

namespace Heal.Split.Select
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {d : ℕ}

lemma ind {β : Type} (S : Finset β) (p : β → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by
  rw [← sum_filter]
  simp

lemma color_mass (f : α → Fin d) : ∑ i, (kept f i).card = Fintype.card α := by
  simp only [kept,ind]
  rw [sum_comm]
  simp

lemma hits_sum (B : Finset (Row α)) (i : Fin d) :
    ∑ f : α → Fin d, (hit B f i).card = ∑ y ∈ B, (painted i y).card := by
  simp only [hit,painted,ind]
  rw [sum_comm]

lemma color_bound (B : Finset (Row α)) (inj : ∀ y ∈ B, Function.Injective y) (i : Fin d) :
    (∑ f : α → Fin d, (hit B f i).card) * d^3 ≤ B.card * Fintype.card (α → Fin d) := by
  rw [hits_sum,sum_mul]
  apply (sum_le_sum (fun y h => paint_count (inj y h) i)).trans_eq
  rw [sum_const,smul_eq_mul]

theorem prune (B : Finset (Row α)) (inj : ∀ y ∈ B, Function.Injective y)
    {n : ℕ} (p : 0 < d) (h : n*d^3+B.card ≤ Fintype.card α*d^2) :
    ∃ S : Finset α, n ≤ S.card ∧ ∀ y ∈ B, ¬ ∀ j, y j ∈ S := by
  letI : NeZero d := ⟨p.ne'⟩
  let K := Fintype.card (α → Fin d)
  have a : 0<K := Fintype.card_pos
  by_contra! e
  have g (i : Fin d) (f : α → Fin d) :
      (kept f i).card < n + (hit B f i).card := by
    have z : (survive B f i).card < n := by
      by_contra! u
      obtain ⟨y,t,k⟩ := e (survive B f i) u
      exact avoid B f i y t k
    exact (deletion B f i).trans_lt (Nat.add_lt_add_right z _)
  have l (i : Fin d) :
      (∑ f : α → Fin d, (kept f i).card)*d^3 < K*(n*d^3+B.card) := by
    have v := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (α → Fin d)).Nonempty)
      (fun f _ => g i f)
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at v
    apply (Nat.mul_lt_mul_of_pos_right v (pow_pos p 3)).trans_le
    rw [add_mul]
    exact (Nat.add_le_add_left (color_bound B inj i) _).trans_eq (by unfold K;ring)
  have t := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin d)).Nonempty)
    (fun i _ => l i)
  rw [← sum_mul,sum_comm] at t
  simp only [color_mass,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
  apply (not_le_of_gt t)
  exact (Nat.mul_le_mul_left d (Nat.mul_le_mul_left K h)).trans_eq (by unfold K;ring)

end
end Heal.Split.Select

/-! ## Extraction -/

namespace Heal.Split.Select
open Finset
open scoped Classical
noncomputable section

def bad (S : Finset (Col ℤ)) (τ : ℕ) : Finset (Row ↥S) :=
  univ.filter fun Y => Function.Injective Y ∧ |det (fun i => (Y i).val)| ≤ (τ:ℤ)

def Config (n : ℕ) (A : ℝ) : Prop :=
  ∃ P : Finset (Point ℝ), P.card = n ∧ (∀ p ∈ P, Project.inside p) ∧
    ∀ X : Row (Point ℝ), Function.Injective X → (∀ i, X i ∈ P) → A ≤ Project.area X

variable {n N τ : ℕ} {A : ℝ} {S : Finset (Col ℤ)}

lemma monotone (c : Config n A) {B : ℝ} (u : B ≤ A) : Config n B := by
  obtain ⟨P,b,f,g⟩ := c
  exact ⟨P,b,f,fun X i v => u.trans (g X i v)⟩

theorem extract (b : ∀ y ∈ S, Project.Box N y) {d : ℕ} (p : 0<d)
    (h : n*d^3+(bad S τ).card ≤ S.card*d^2)
    (z : ∀ Y : Row (Col ℤ), (∀ i, Project.Box N (Y i)) →
      (τ:ℤ) ≤ |det Y| → A ≤ Project.area (Project.point ∘ Y)) : Config n A := by
  obtain ⟨U,l,e⟩ := prune (bad S τ) (fun _ u => (mem_filter.mp u).2.1) p
    (n:=n) (by simpa only [Fintype.card_coe] using h)
  obtain ⟨D,g,r⟩ := exists_subset_card_eq l
  let f : ↥S → Point ℝ := fun x => Project.point x.val
  have v : Function.Injective f := fun x y t =>
    Subtype.ext (Project.point_inj (b _ x.property) (b _ y.property) t)
  refine ⟨D.image f,(card_image_of_injective _ v).trans r,?_,?_⟩
  · intro y t
    obtain ⟨x,_,rfl⟩ := mem_image.mp t
    exact (b _ x.property).inside
  intro X j t
  choose Y a w using fun i => mem_image.mp (t i)
  have k : Function.Injective Y := fun i m h => j ((w i).symm.trans ((congrArg f h).trans (w m)))
  have o : (τ:ℤ) ≤ |det (fun i => (Y i).val)| := by
    by_contra! u
    exact e Y (mem_filter.mpr ⟨mem_univ _,k,u.le⟩) (fun i => g (a i))
  have q := z (fun i => (Y i).val) (fun i => b _ (Y i).property) o
  rw [show X = Project.point ∘ (fun i => (Y i).val) from (funext w).symm]
  exact q

end
end Heal.Split.Select

/-! ## Moments -/

namespace Heal.Split.Select
open Finset
open scoped Classical
noncomputable section

variable {Ω : Type} {n d τ : ℕ}

theorem outcome (S : Ω → Finset (Col ℤ)) (W : Finset Ω) (p : Ω → ℝ)
    (g : ∀ i ∈ W, 0 ≤ p i) (f : ∑ i ∈ W, p i = 1)
    (h : (n:ℝ)*d^3 + ∑ i ∈ W, p i * (bad (S i) τ).card ≤
       (∑ i ∈ W, p i * (S i).card) * d^2) :
    ∃ i ∈ W, n*d^3 + (bad (S i) τ).card ≤ (S i).card*d^2 := by
  have r : ∃ i ∈ W, 0 < p i := by
    by_contra! q
    have t := sum_nonpos q
    linarith
  obtain ⟨i,x,u⟩ := r
  by_contra! e
  have l (j : Ω) (y : j ∈ W) : ((S j).card:ℝ) * d^2 < (n:ℝ)*d^3 + (bad (S j) τ).card :=
    by exact_mod_cast e j y
  have z : ∑ j ∈ W, p j * (((S j).card:ℝ)*d^2) <
      ∑ j ∈ W, p j * ((n:ℝ)*d^3 + (bad (S j) τ).card) :=
    sum_lt_sum (fun j y => mul_le_mul_of_nonneg_left (l j y).le (g j y))
      ⟨i,x,mul_lt_mul_of_pos_left (l i x) u⟩
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,f,one_mul] at z
  exact (not_lt_of_ge h) z

theorem moments {r m : ℕ} {s : Params r} (u : Uniform s m)
    (S : Ω → Finset (Col ℤ)) (W : Finset Ω) (p : Ω → ℝ)
    (g : ∀ i ∈ W, 0 ≤ p i) (f : ∑ i ∈ W, p i = 1)
    (b : ∀ i ∈ W, ∀ y ∈ S i, Project.Box (Project.boxSide r m s.F) y)
    (l : 0 < d) {c C : ℝ}
    (a : c * Project.pop r m s.F ≤ ∑ i ∈ W, p i * (S i).card)
    (t : ∑ i ∈ W, p i * (bad (S i) (s.L/2)).card ≤ C * Project.pop r m s.F)
    (v : 2*C ≤ c*d^2) (z : 2*(n:ℝ)*d ≤ c * Project.pop r m s.F) :
    Config n ((r:ℝ)/(16*(Project.pop r m s.F:ℝ)^2)) := by
  have e : (n:ℝ)*d^3 + ∑ i ∈ W, p i * (bad (S i) (s.L/2)).card ≤
      (∑ i ∈ W, p i * (S i).card) * d^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right a (sq_nonneg _))
    have q := mul_le_mul_of_nonneg_right z (sq_nonneg (d:ℝ))
    have k := mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (Project.pop r m s.F) : (0:ℝ) ≤ _)
    linarith
  obtain ⟨i,x,y⟩ := outcome S W p g f e
  exact extract (b i x) l y (Project.projected_scale u)

end
end Heal.Split.Select

/-! ## Exponent -/

namespace Heal.Split.Select
noncomputable section

def scale (n : ℕ) : ℝ := (n:ℝ)^(17/1494:ℝ) / (Real.log n)^(19/1494:ℝ)
def target (n : ℕ) : ℝ := (n:ℝ)^(-2+17/1494:ℝ) / (Real.log n)^(19/1494:ℝ)

lemma target_eq {n : ℕ} (h : 0<n) : target n = scale n / (n:ℝ)^2 := by
  have x : (0:ℝ)<n := by exact_mod_cast h
  rw [target,scale,Real.rpow_add x,Real.rpow_neg x.le,Real.rpow_two]
  ring

lemma scale_pow {n : ℕ} (h : 1<n) :
    scale n ^ 1494 = (n:ℝ)^17 / (Real.log n)^19 := by
  have v : (1:ℝ)<n := by exact_mod_cast h
  have l := Real.log_pos v
  rw [scale,div_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    ← Real.rpow_mul_natCast l.le,show (17/1494:ℝ)*(↑(1494:ℕ):ℝ) = ↑(17:ℕ) by norm_num,
    show (19/1494:ℝ)*(↑(1494:ℕ):ℝ) = ↑(19:ℕ) by norm_num,
    Real.rpow_natCast,Real.rpow_natCast]

variable {r n : ℕ} {s : Params r}

lemma scale_upper (u : Uniform s (width r)) (v : r ≤ n)
    (b : n ≤ Project.pop r (width r) s.F) : scale n ≤ 2*r := by
  have g := s.large
  have h : 1<n := by omega
  have q : (1:ℝ)<r := by exact_mod_cast (by omega : 1<r)
  have l : (1:ℝ)<n := by exact_mod_cast h
  have z := Real.log_pos q
  have t := Real.log_pos l
  apply le_of_pow_le_pow_left₀ (by decide : (1494:ℕ) ≠ 0) (by positivity)
  rw [scale_pow h,div_le_iff₀ (pow_pos t 19),mul_pow]
  have f := (Project.log_powers u).2
  have i : (n:ℝ)^17 ≤ (Project.pop r (width r) s.F:ℝ)^17 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast b) _
  apply (i.trans f).trans
  have j := Real.log_le_log (show 0 < (r:ℝ) by linarith) (by exact_mod_cast v : (r:ℝ) ≤ n)
  have p : (2:ℝ)^323 ≤ (2:ℝ)^1494 := pow_le_pow_right₀ (by norm_num) (by decide)
  exact mul_le_mul (mul_le_mul_of_nonneg_right p (by positivity))
    (pow_le_pow_left₀ z.le j _) (by positivity) (by positivity)

theorem exponent (u : Uniform s (width r)) (v : r ≤ n)
    (b : n ≤ Project.pop r (width r) s.F) {M : ℝ} (e : 0 < M)
    (a : (Project.pop r (width r) s.F:ℝ) ≤ M*n)
    (w : Config n ((r:ℝ)/(16*(Project.pop r (width r) s.F:ℝ)^2))) :
    Config n (target n/(32*M^2)) := by
  have g := s.large
  have h : 0<n := by omega
  have p := h.trans_le b
  apply monotone w
  rw [target_eq h,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2*(r:ℝ)*(16*(Project.pop r (width r) s.F:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (scale_upper u v b) (by positivity)
    _ ≤ 2*(r:ℝ)*(16*(M*n)^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2) (by norm_num)) (by positivity)
    _ = _ := by ring

end
end Heal.Split.Select

/-! ## Growth -/

namespace Heal.Split.Select
noncomputable section

variable {n : ℕ}
lemma log_big (h : 4 ≤ n) : 1 ≤ Real.log n := by
  have e : (4:ℝ) ≤ n := by exact_mod_cast h
  apply le_trans _ (Real.log_le_log (show (0:ℝ)<2*2 by norm_num) (by linarith : 2*2 ≤ (n:ℝ)))
  rw [Real.log_mul (by norm_num) (by norm_num)]
  have v := Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [Real.log_inv] at v
  linarith

lemma scale_positive (h : 1<n) : 0<scale n := by
  have v : (1:ℝ)<n := by exact_mod_cast h
  have l := Real.log_pos v
  unfold scale
  positivity

lemma scale_bound (h : 4≤n) : scale n ^ 2 ≤ (n:ℝ) := by
  have v : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have l := log_big h
  apply le_of_pow_le_pow_left₀ (by decide : (1494:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,mul_comm (2:ℕ),pow_mul,scale_pow (by omega : 1<n)]
  have b := div_le_self (by positivity : 0 ≤ (n:ℝ)^17) (one_le_pow₀ (n:=19) l)
  have t : 0 ≤ Real.log n := by linarith
  apply (pow_le_pow_left₀ (by positivity) b 2).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ v.le (by decide)

lemma log_power (h : 1<n) : Real.log n ^ 19 ≤ (10:ℝ)^19 * (n:ℝ)^2 := by
  have b : (1:ℝ)<n := by exact_mod_cast h
  have v : 0<(n:ℝ) := by linarith
  have r := Real.log_pos b
  have f := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos v (1/10:ℝ))
  rw [Real.log_rpow v] at f
  have g : Real.log n ≤ 10 * (n:ℝ)^(1/10:ℝ) := by linarith
  apply (pow_le_pow_left₀ r.le g 19).trans
  rw [mul_pow,← Real.rpow_mul_natCast v.le]
  exact mul_le_mul_of_nonneg_left
    (by rw [← Real.rpow_two];exact Real.rpow_le_rpow_of_exponent_le b.le (by norm_num)) (by positivity)

lemma n_power (h : 1<n) : (n:ℝ)^15 ≤ (10*scale n)^1494 := by
  have b : (1:ℝ)<n := by exact_mod_cast h
  have l := Real.log_pos b
  rw [mul_pow,scale_pow h,← mul_div_assoc,le_div_iff₀ (pow_pos l 19)]
  calc
    _ ≤ (n:ℝ)^15*(10^19*(n:ℝ)^2) := mul_le_mul_of_nonneg_left (log_power h) (by positivity)
    _ = 10^19*(n:ℝ)^17 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) (by positivity)

end
end Heal.Split.Select

/-! ## Interval -/

namespace Heal.Split.Select
noncomputable section

variable {n r : ℕ} {B : ℝ} {s : Params r}

def factor (B : ℝ) := (2:ℝ)^323 * (2*(100*B))^1494

lemma one_factor (b : 1≤B) : 1 ≤ factor B :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))

lemma log_compare (h : 1<n) (g : 1<r) (k : 10*scale n ≤ (r:ℝ)) :
    Real.log n ≤ 100*Real.log r := by
  have p := scale_positive h
  have x : (1:ℝ)<n := by exact_mod_cast h
  have y : (1:ℝ)<r := by exact_mod_cast g
  have t : (n:ℝ) ≤ (r:ℝ)^100 := by
    apply le_of_pow_le_pow_left₀ (by decide : (15:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul]
    exact (n_power h).trans ((pow_le_pow_left₀ (by positivity) k _).trans
      (pow_le_pow_right₀ y.le (by decide)))
  have f := Real.log_le_log (show 0<(n:ℝ) by linarith) t
  rw [Real.log_pow] at f
  simpa using f

lemma scale_start (h : 4≤n) (b : 1≤B) {A : ℝ} (a : A^1494 ≤ (n:ℝ)) :
    A ≤ 100*B*scale n := by
  have g := scale_positive (show 1<n by omega)
  have k : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  apply le_of_pow_le_pow_left₀ (by decide : (1494:ℕ) ≠ 0) (by positivity)
  exact a.trans ((le_self_pow₀ k (by decide : (15:ℕ) ≠ 0)).trans
    ((n_power (by omega : 1<n)).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith : 10≤100*B) g.le) 1494)))

lemma interval_end (h : 4≤n) (a : (2*(100*B))^2 ≤ (n:ℝ))
    (t : (r:ℝ) ≤ 2*(100*B*scale n)) : r ≤ n := by
  have q : 2*(100*B*scale n) ≤ (n:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [← mul_assoc,mul_pow,pow_two (n:ℝ)]
    exact mul_le_mul a (scale_bound h) (by positivity) (by positivity)
  exact_mod_cast t.trans q

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem interval_pop (u : Uniform s (width r)) (h : 4≤n) (b : 1≤B)
    (a : (2*(100*B))^2 ≤ (n:ℝ)) (v : 100*B*scale n ≤ (r:ℝ))
    (t : (r:ℝ) ≤ 2*(100*B*scale n)) :
    r ≤ n ∧ B*n ≤ (Project.pop r (width r) s.F:ℝ) ∧
    (Project.pop r (width r) s.F:ℝ) ≤ factor B*n := by
  have l := s.large
  have g : 1<r := by omega
  have j : 1<n := by omega
  have y : (1:ℝ)<r := by exact_mod_cast g
  have q := interval_end h a t
  have c := scale_positive j
  have m := Real.log_pos y
  have p := log_big h
  have o : (n:ℝ)^17 = scale n ^ 1494 * Real.log n ^ 19 := by
    rw [scale_pow j,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨low,high⟩ := Project.log_powers u
  refine ⟨q,?_,?_⟩
  · have w := log_compare j g ((mul_le_mul_of_nonneg_right (by linarith : 10≤100*B) c.le).trans v)
    apply le_of_pow_le_pow_left₀ (by decide : (17:ℕ) ≠ 0) (by positivity)
    apply le_trans _ low
    rw [mul_pow,o]
    calc
      _ ≤ B^17*(scale n^1494*(100*Real.log r)^19) := by gcongr
      _ = (100^19*B^17)*scale n^1494*Real.log r^19 := by rw [mul_pow (100:ℝ) (Real.log r)];ring
      _ ≤ (100^1494*B^1494)*scale n^1494*Real.log r^19 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide))
            (pow_le_pow_right₀ b (by decide)) (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow,← mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v _) (by positivity)
  have k := one_factor b
  apply le_of_pow_le_pow_left₀ (by decide : (17:ℕ) ≠ 0) (by positivity)
  apply high.trans
  have u₁ := Real.log_le_log (show (0:ℝ)<r by linarith) (by exact_mod_cast q : (r:ℝ) ≤ n)
  calc
    _ ≤ 2^323*(2*(100*B*scale n))^1494*Real.log n^19 := by gcongr
    _ = factor B * (n:ℝ)^17 := by
      rw [o,← mul_assoc (2:ℝ) (100*B),mul_pow,factor]
      ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ k (by decide : (17:ℕ) ≠ 0)) (by positivity)

end
end Heal.Split.Select

/-! ## Conclusion -/

namespace Heal.Split.Select
open Finset
open scoped Classical
noncomputable section

/-- A sufficiently large prime in the stated residue class in every dyadic interval. -/
def PrimeSupply := ∃ A : ℝ, ∀ X : ℝ, A ≤ X →
  ∃ r : ℕ, r.Prime ∧ r % 3 = 1 ∧ X ≤ r ∧ (r:ℝ) ≤ 2*X

/-- A finite distribution on possible passing sets with the two moment bounds. -/
def HasMoments (r : ℕ) (c C : ℝ) :=
  ∃ s : Params r, Uniform s (width r) ∧
  ∃ (W : Finset (Finset (Col ℤ))) (p : Finset (Col ℤ) → ℝ),
    (∀ S ∈ W, 0 ≤ p S) ∧ (∑ S ∈ W, p S = 1) ∧
    (∀ S ∈ W, ∀ y ∈ S, Project.Box (Project.boxSide r (width r) s.F) y) ∧
    (c * Project.pop r (width r) s.F ≤ ∑ S ∈ W, p S * S.card) ∧
    (∑ S ∈ W, p S * (bad S (s.L/2)).card ≤ C * Project.pop r (width r) s.F)

def MomentSupply := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ r₀ : ℕ, ∀ r : ℕ,
  r₀ ≤ r → r.Prime → r % 3 = 1 → HasMoments r c C

lemma constants {c C : ℝ} (a : 0 < c) :
    ∃ d : ℕ, 0 < d ∧ 2*C ≤ c*d^2 ∧ ∃ B : ℝ, 1≤B ∧ 2*d ≤ c*B := by
  obtain ⟨d,p⟩ := exists_nat_gt (max 1 (2*C/c))
  have l : (1:ℝ)<d := (le_max_left ..).trans_lt p
  have t : 2*C/c < d := (le_max_right ..).trans_lt p
  have f : 2*C ≤ c*d := by rw [mul_comm c];exact (div_lt_iff₀ a).mp t |>.le
  refine ⟨d,by exact_mod_cast (show (0:ℝ)<d by linarith),?_,max 1 (2*d/c),le_max_left ..,?_⟩
  · exact f.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ l.le (by decide : (2:ℕ) ≠ 0)) a.le)
  rw [mul_comm c]
  exact (div_le_iff₀ a).mp (le_max_right ..)

theorem matched {r n d : ℕ} {c C B : ℝ} (m : HasMoments r c C)
    (a : 0<c) (p : 0 < d) (k : 2*C ≤ c*d^2) (b : 1 ≤ B) (l : 2*d ≤ c*B)
    (g : 4 ≤ n) (v : (2*(100*B))^2 ≤ (n:ℝ)) (e : 100*B*scale n ≤ (r:ℝ))
    (t : (r:ℝ) ≤ 2*(100*B*scale n)) : Config n (target n/(32*(factor B)^2)) := by
  obtain ⟨s,u,W,f,pos,w,h,i,j⟩ := m
  obtain ⟨q,o,x⟩ := interval_pop u g b v e t
  have z : 2*(n:ℝ)*d ≤ c*Project.pop r (width r) s.F := by
    calc
      _ = 2*(d:ℝ)*n := by ring
      _ ≤ c*B*n := mul_le_mul_of_nonneg_right l (by positivity)
      _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left o a.le
  have h₁ := (zero_lt_one.trans_le (one_factor b))
  have y : n ≤ Project.pop r (width r) s.F := by
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg n : (0:ℝ) ≤ _) b).trans o
  exact exponent u q y h₁ x (moments u (fun Y => Y) W f pos w h p i j k z)

/-- Conditional on the two explicit supplies. No sampling assumption is discharged here. -/
theorem from_moments (primes : PrimeSupply) (means : MomentSupply) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Config n (K * target n) := by
  obtain ⟨A,q⟩ := primes
  obtain ⟨c,C,a,_,r₀,t⟩ := means
  obtain ⟨d,p,k,B,b,l⟩ := constants (C:=C) a
  let X := max A (r₀:ℝ)
  obtain ⟨n₀,w⟩ := exists_nat_gt (max (X^1494) ((2*(100*B))^2))
  have z := zero_lt_one.trans_le (one_factor b)
  refine ⟨1/(32*(factor B)^2),by positivity,max 4 n₀,?_⟩
  intro n u
  obtain ⟨g,y⟩ := max_le_iff.mp u
  have v := w.le.trans (Nat.cast_le.mpr y)
  obtain ⟨i,j⟩ := max_le_iff.mp v
  have o := scale_start g b i
  obtain ⟨r,h,e,v₁,v₂⟩ := q _ ((le_max_left ..).trans o)
  have rge : r₀ ≤ r := by exact_mod_cast ((le_max_right ..).trans o).trans v₁
  rw [one_div,inv_mul_eq_div]
  exact matched (t r rge h e) a p k b l g j v₁ v₂

end
end Heal.Split.Select

/-! ## MeanF -/

namespace Heal.Split.Sample
open Finset
open scoped Classical
noncomputable section

def avg {α : Type} [Fintype α] (f : α → ℝ) := (∑ x, f x) / Fintype.card α
def yes (P : Prop) : ℝ := if P then 1 else 0
lemma yes_of {P : Prop} (h : P) : yes P=1 := if_pos h
lemma no_of {P : Prop} (h : ¬P) : yes P=0 := if_neg h
lemma yes_nn (P : Prop) : 0 ≤ yes P := by unfold yes;split <;> norm_num
lemma yes_le (P : Prop) : yes P ≤ 1 := by unfold yes;split <;> norm_num
lemma yes_and (P Q : Prop) : yes (P ∧ Q) = yes P * yes Q := by
  by_cases p : P <;> by_cases q : Q <;> simp [yes,p,q]

variable {α β : Type} [Fintype α]

lemma avg_const [Nonempty α] (r : ℝ) : avg (fun _ : α => r) = r := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

lemma avg_mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma avg_const_le [Nonempty α] {f : α → ℝ} {v : ℝ} (h : ∀ i, v ≤ f i) : v ≤ avg f := by
  exact (avg_const (α:=α) v).ge.trans (avg_mono h)

lemma avg_le_const [Nonempty α] {f : α → ℝ} {v : ℝ} (h : ∀ i, f i ≤ v) : avg f ≤ v := by
  exact (avg_mono h).trans_eq (avg_const (α:=α) v)

lemma avg_add (f g : α → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

lemma avg_mul (f : α → ℝ) (c : ℝ) : avg (fun x => c * f x) = c * avg f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

lemma avg_right (f : α → ℝ) (c : ℝ) : avg (fun x => f x * c) = avg f * c := by
  rw [avg,avg,← sum_mul,mul_div_right_comm]

lemma sum_div (S : Finset β) (f : β → ℝ) (c : ℝ) :
    (∑ x ∈ S, f x) / c = ∑ x ∈ S, f x/c := by
  simp only [div_eq_mul_inv,sum_mul]

lemma avg_sum (S : Finset β) (f : α → β → ℝ) :
    avg (fun x => ∑ y ∈ S, f x y) = ∑ y ∈ S, avg (fun x => f x y) := by
  simp only [avg,← sum_div]
  rw [sum_comm]

lemma sum_yes (S : Finset β) (p : β → Prop) [DecidablePred p] :
    (∑ i ∈ S, yes (p i)) = (S.filter p).card := by
  calc
    _ = ∑ i ∈ S.filter p, (1:ℝ) := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [yes,h]
    _ = _ := by simp

lemma avg_yes (p : α → Prop) [DecidablePred p] :
    avg (fun i => yes (p i)) = ((univ.filter p).card:ℝ) / Fintype.card α := by
  rw [avg,sum_yes]

lemma avg_prod [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div,div_div]
  rw [mul_comm (Fintype.card α:ℝ)]

lemma avg_swap [Fintype β] (f : α → β → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,← sum_div,div_div]
  rw [sum_comm,mul_comm (Fintype.card α:ℝ)]

lemma avg_congr {f g : α → ℝ} (h : ∀ i, f i = g i) : avg f = avg g := congrArg avg (funext h)

lemma avg_equiv [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avg (fun a => f (e a)) = avg f := by
  rw [avg,avg,Equiv.sum_comp,Fintype.card_congr e]

end
end Heal.Split.Sample

/-! ## Refresh -/

namespace Heal.Split.Sample
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq α]

def refresh (i : α) (x : (α → β) × β) := (Function.update x.1 i x.2,x.1 i)
lemma refresh_twice (i : α) (x : (α → β) × β) : refresh i (refresh i x)=x := by
  simp [refresh]

def redraw (i : α) : (α → β) × β ≃ (α → β) × β :=
  ⟨refresh i,refresh i,refresh_twice i,refresh_twice i⟩

variable [Fintype α] [Fintype β] [Nonempty β]

lemma avg_update (i : α) (f : (α → β) → ℝ) :
    avg f = avg (fun g => avg (fun b => f (Function.update g i b))) := by
  have t := avg_equiv (redraw (β:=β) i) (fun x => f x.1)
  rw [avg_prod,avg_prod (fun x => f x.1)] at t
  simp only [avg_const] at t
  exact t.symm

lemma avg_one (i : α) (f : β → ℝ) :
    avg (fun g : α → β => f (g i)) = avg f := by
  rw [avg_update i]
  simp only [Function.update_self,avg_const]

lemma independent (i : α) (f : β → ℝ) (g : (α → β) → ℝ)
    (e : ∀ x y, g (Function.update x i y) = g x) :
    avg (fun x : α → β => f (x i) * g x) = avg f * avg g := by
  rw [avg_update i]
  simp only [Function.update_self,e,avg_right,avg_mul]

end
end Heal.Split.Sample

/-! ## Strip -/

namespace Heal.Split.Sample
open Finset
open scoped Classical
noncomputable section

variable {J : ℕ} [NeZero J]
def level (x : Fin J) : ℝ := (x.val:ℝ)/J

lemma levels (x : Fin J) : 0 ≤ level x ∧ level x < 1 := by
  have pj := Nat.pos_of_ne_zero (NeZero.ne J)
  exact ⟨by unfold level;positivity,(div_lt_one (by positivity : 0 < (J:ℝ))).mpr (by exact_mod_cast x.isLt)⟩

lemma narrow (P : Fin J → Prop) {a : ℝ} (n : 0 ≤ a)
    (h : ∀ i j, P i → P j → level i - level j ≤ a) :
    avg (fun i => yes (P i)) ≤ a + 1/J := by
  have pj := Nat.pos_of_ne_zero (NeZero.ne J)
  let S := univ.filter P
  rw [avg_yes,Fintype.card_fin]
  rcases eq_empty_or_nonempty S with e|e
  · rw [show univ.filter P = ∅ from e,card_empty,Nat.cast_zero,zero_div]
    positivity
  obtain ⟨x,u,g⟩ := exists_min_image S Fin.val e
  obtain ⟨y,v,b⟩ := exists_max_image S Fin.val e
  have j := g y v
  have d : S.image Fin.val ⊆ Icc x.val y.val :=
    image_subset_iff.mpr fun i l => mem_Icc.mpr ⟨g i l,b i l⟩
  have c := card_le_card d
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at c
  have w : (S.card:ℝ)+x.val ≤ y.val+1 := by exact_mod_cast (show S.card+x.val ≤ y.val+1 by omega)
  have l := h y x (mem_filter.mp v).2 (mem_filter.mp u).2
  rw [level,level,← sub_div,div_le_iff₀ (by positivity)] at l
  change (S.card:ℝ)/J ≤ _
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

lemma strip {P : Fin J → Prop} (f : Fin J → ℝ) {c D u : ℝ} (h : 0 < D) (r : 0 ≤ u)
    (a : ∀ i, P i → |f i| ≤ u)
    (e : ∀ i j, f i - f j = (level i-level j)*c) (s : D ≤ |c|) :
    avg (fun i => yes (P i)) ≤ 2*u/D + 1/J := by
  apply narrow P (by positivity)
  intro i j v w
  have g := abs_sub_le (f i) 0 (f j)
  rw [sub_zero,zero_sub,abs_neg,e,abs_mul] at g
  rw [le_div_iff₀ h]
  exact (mul_le_mul (le_abs_self _) s h.le (abs_nonneg _)).trans
    (g.trans ((add_le_add (a i v) (a j w)).trans_eq (by ring)))

end
end Heal.Split.Sample

/-! ## Directional -/

namespace Heal.Split.Sample
open Finset Shell
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} [NeZero J]

def slope (θ : I → Fin J) (k : I) := level (θ k)

omit [NeZero J] in
lemma updated (θ : I → Fin J) (k : I) (x : I → ℝ) (i j : Fin J) :
    energy (slope (Function.update θ k i)) x - energy (slope (Function.update θ k j)) x =
      (level i - level j)*x k := by
  rw [energy,energy,← sum_sub_distrib,sum_eq_single k]
  · simp [slope,sub_mul]
  · intro a _ u
    simp [slope,u]
  simp

lemma direction {D u : ℝ} (x y : I → ℝ) (k : I) (a : 0 ≤ u) (p : 0 < D)
    (l : D ≤ |x k - y k|) :
    avg (fun θ : I → Fin J => yes (|energy (slope θ) x-energy (slope θ) y| ≤ u)) ≤
      2*u/D + 1/J := by
  rw [avg_update k]
  apply avg_le_const
  intro θ
  refine strip (fun i => energy (slope (Function.update θ k i)) x -
    energy (slope (Function.update θ k i)) y) p a (fun _ h => h) ?_ l
  intro i j
  rw [sub_sub_sub_comm,updated,updated,mul_sub]

end
end Heal.Split.Sample

/-! ## Offsets -/

namespace Heal.Split.Sample
open Finset Shell Count
open scoped Classical
noncomputable section

def offsets (R : ℝ) := (Count.box ⌊R⌋₊).erase Count.zero

lemma offsets_mem {x : V} {R : ℝ} :
    x ∈ offsets R ↔ x≠Count.zero ∧ ht x ≤ ⌊R⌋₊ := by
  rw [offsets,mem_erase,mem_box]

lemma largest (x : V) : ∃ i, |(vec x i:ℝ)| = ht x := by
  have l : x.a.natAbs=ht x ∨ x.u.natAbs=ht x ∨ x.v.natAbs=ht x := by unfold ht;omega
  have p (i : Fin 3) (h : (vec x i).natAbs = ht x) : |(vec x i:ℝ)| = ht x := by
    rw [← h,Int.cast_natAbs,Int.cast_abs]
  rcases l with e|e|e
  · exact ⟨0,p 0 e⟩
  · exact ⟨1,p 1 e⟩
  exact ⟨2,p 2 e⟩

lemma as_offset {R : ℝ} (u : 0 ≤ R) (b : Row ℤ) (h : b ≠ 0) (k : length2 b ≤ R^2) :
    ∃ x ∈ offsets R, vec x = b := by
  let x : V := ⟨b 0,b 1,b 2⟩
  have g : vec x=b := funext fun i => by rcases cases3 i with rfl|rfl|rfl <;> rfl
  refine ⟨x,offsets_mem.mpr ⟨?_,?_⟩,g⟩
  · intro e
    exact h (g.symm.trans (by rw [e];funext i;rcases cases3 i with rfl|rfl|rfl <;> rfl))
  obtain ⟨i,e⟩ := largest x
  rw [g] at e
  apply Nat.le_floor
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) u
  rw [← e,sq_abs]
  exact (single_le_sum (f:=fun i => (b i:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans k

lemma offsets_sum {R : ℝ} (u : 0 ≤ R) :
    ∑ x ∈ offsets R, cost x ≤ 72*R^2 := by
  apply (ambient (R:=⌊R⌋₊) (fun _ h => (offsets_mem.mp h).1) (fun _ h => (offsets_mem.mp h).2)).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.floor_le u) 2) (by norm_num)

end
end Heal.Split.Sample

/-! ## Rejection -/

namespace Heal.Split.Sample
open Finset Shell Count
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : ℕ} [NeZero J] {m T : ℝ}

def rejects (m T : ℝ) (θ w : Axes ι → ℝ) :=
  ∃ b : Row ℤ, b ≠ 0 ∧ length2 b ≤ (T/m)^2 ∧
    |energy θ (move T w b) - energy θ w| ≤ widthCell m

lemma offset_hit (h : 1 ≤ m) (p : 0 < T) (a : 1/(J:ℝ) ≤ widthCell m)
    (w : Axes ι → ℝ) (x : V) (g : x ∈ offsets (T/m)) :
    avg (fun θ : Axes ι → Fin J =>
      yes (|energy (slope θ) (move T w (vec x)) - energy (slope θ) w| ≤ widthCell m)) ≤
      3*widthCell m*T*cost x := by
  have mp : 0<m := by linarith
  have z := ht_pos.mpr (offsets_mem.mp g).1
  have s : (ht x:ℝ) ≤ T := by
    exact (Nat.cast_le.mpr (offsets_mem.mp g).2).trans
      ((Nat.floor_le (by positivity : 0 ≤ T/m)).trans (div_le_self p.le h))
  obtain ⟨i,c⟩ := largest x
  have e : (ht x:ℝ)/T ≤ |move T w (vec x) (.inr i) - w (.inr i)| := by
    simp [move,abs_div,abs_of_pos p,c]
  have n : 0 ≤ widthCell m := by unfold widthCell;positivity
  apply (direction _ _ _ n (by positivity) e).trans
  have l : 1/(J:ℝ) ≤ widthCell m*T/ht x := by
    apply a.trans
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left s n
  apply (add_le_add (le_refl _) l).trans_eq
  rw [cost]
  field_simp
  ring

lemma reject_bound (h : 1 ≤ m) (p : 0 < T) (a : 1/(J:ℝ) ≤ widthCell m)
    (w : Axes ι → ℝ) :
    avg (fun θ : Axes ι → Fin J => yes (rejects m T (slope θ) w)) ≤ 54*T^3/m^4 := by
  have mp : 0 < m := by linarith
  let f (θ : Axes ι → Fin J) (x : V) :=
    yes (|energy (slope θ) (move T w (vec x)) - energy (slope θ) w| ≤ widthCell m)
  have r : 0 ≤ T/m := by positivity
  have l (θ : Axes ι → Fin J) : yes (rejects m T (slope θ) w) ≤
      ∑ x ∈ offsets (T/m), f θ x := by
    by_cases q : rejects m T (slope θ) w
    · rw [yes_of q]
      obtain ⟨b,g,u,d⟩ := q
      obtain ⟨x,t,e⟩ := as_offset r b g u
      apply le_trans _ (single_le_sum (f:=f θ) (fun _ _ => yes_nn _) t)
      unfold f
      rw [e,yes_of d]
    rw [no_of q]
    exact sum_nonneg fun _ _ => yes_nn _
  apply (avg_mono l).trans
  rw [avg_sum]
  apply (sum_le_sum (offset_hit h p a w)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (offsets_sum r) (by unfold widthCell;positivity)).trans_eq
  unfold widthCell
  field_simp
  ring

end
end Heal.Split.Sample

/-! ## Lookup -/

namespace Heal.Split.Sample
open Finset Shell
open scoped Classical
noncomputable section

abbrev Axis := Axes DigitIndex
abbrev Vector := Axis → ℝ

def colors (m : ℕ) := 800*m^2
lemma colors_pos {m : ℕ} (h : 0<m) : 0 < colors m := by unfold colors;positivity
instance colorNe {m : ℕ} [NeZero m] : NeZero (colors m) :=
  ⟨(colors_pos (Nat.pos_of_ne_zero (NeZero.ne m))).ne'⟩

abbrev Draw (m : ℕ) := (Axis → Fin (colors m)) × Fin (colors m)
def tiny (w : Vector) := ∀ i, 0 ≤ w i ∧ w i ≤ 2

lemma energy_range {w : Vector} (b : tiny w) {J : ℕ} [NeZero J] (θ : Axis → Fin J) :
    0 ≤ energy (slope θ) w ∧ energy (slope θ) w < 200 := by
  constructor
  · apply sum_nonneg
    exact fun i _ => add_nonneg (sq_nonneg _) (mul_nonneg (levels (θ i)).1 (b i).1)
  have h (i : Axis) : w i ^ 2 + slope θ i * w i ≤ 6 := by
    obtain ⟨v,u⟩ := b i
    have e : slope θ i ≤ 1 := (levels (θ i)).2.le
    nlinarith
  apply lt_of_le_of_lt (sum_le_sum (s:=univ) (fun i _ => h i))
  rw [sum_const,card_univ,dimension,nsmul_eq_mul]
  norm_num

lemma mesh {m : ℕ} (u : 0 < m) :
    (1:ℝ)/colors m ≤ widthCell m ∧ widthCell m ≤ (200:ℝ)/colors m := by
  unfold colors widthCell
  push_cast
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma lookup {m : ℕ} [NeZero m] {w : Vector} (b : tiny w) (θ : Axis → Fin (colors m)) :
    ∃ k : Fin (colors m), ⌊energy (slope θ) w / widthCell m⌋ = k.val := by
  obtain ⟨v,u⟩ := energy_range b θ
  have h := Nat.pos_of_ne_zero (NeZero.ne m)
  have p : (0:ℝ)<widthCell m := by unfold widthCell;positivity
  have l : energy (slope θ) w / widthCell m < (colors m:ℝ) := by
    rw [div_lt_iff₀ p]
    suffices (200:ℝ) = colors m * widthCell m by exact u.trans_eq this
    unfold colors widthCell
    push_cast
    field_simp
    ring
  have a := Int.floor_nonneg.mpr (div_nonneg v p.le)
  have t := (Int.floor_lt (a:=energy (slope θ) w / widthCell m) (z:=(colors m:ℤ))).mpr
    (by simpa using l)
  exact ⟨⟨⌊energy (slope θ) w / widthCell m⌋.toNat,by omega⟩,by exact (Int.toNat_of_nonneg a).symm⟩

end
end Heal.Split.Sample

/-! ## Small -/

namespace Heal.Split.Sample
open Shell Finset
noncomputable section

variable {r m N : ℕ} {s : Params r} {y : Col ℤ}

lemma digit_bound (u : Uniform s m) (w : s.Word) (k : DigitIndex) :
    0 ≤ digits s w k ∧ digits s w k < m := by
  have a := (w k.1).1.isLt
  have b := (w k.1).2.1.isLt
  have c := (w k.1).2.2.isLt
  have e := u.same k.1
  have g := u.pos
  have l : slots k.1 (s.m k.1) ≤ m := by unfold slots;split <;> omega
  unfold digits
  dsimp only
  split_ifs <;> omega

def testVec (s : Params r) (m N : ℕ) (w : s.Word) (y : Col ℤ) : Vector :=
  pack m N (digits s w) (vec y)

lemma small_vec (u : Uniform s m) (b : Project.Box N y) (w : s.Word) : tiny (testVec s m N w y) := by
  have d {a : ℤ} {n : ℕ} (x : 0 ≤ a) (z : a < 2*(n:ℤ)) :
      0 ≤ (a:ℝ)/n ∧ (a:ℝ)/n ≤ 2 := by
    have p : 0<n := by omega
    exact ⟨div_nonneg (by exact_mod_cast x) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast z.le)⟩
  rintro (k|i)
  · obtain ⟨p,q⟩ := digit_bound u w k
    exact d p (by omega : digits s w k < 2*(m:ℤ))
  unfold Project.Box at b
  change 0 ≤ (vec y i:ℝ)/N ∧ (vec y i:ℝ)/N ≤ 2
  apply d <;> rcases cases3 i with rfl|rfl|rfl
  · exact b.2.1
  · exact b.2.2.2.1
  · change 0 ≤ y.v;omega
  · change y.a < 2*(N:ℤ);omega
  · change y.u < 2*(N:ℤ);omega
  exact b.2.2.2.2.2.2

end
end Heal.Split.Sample

/-! ## Solo -/

namespace Heal.Split.Sample
open Finset Shell
open scoped Classical
noncomputable section

variable {m : ℕ} [NeZero m] {T : ℝ} {w : Vector}

def accepted (m : ℕ) (T : ℝ) (w : Vector) (x : Draw m) :=
  passes m T (slope x.1) x.2.val w

omit [NeZero m] in
lemma passed_iff (x : Draw m) : accepted m T w x ↔
    ⌊energy (slope x.1) w / widthCell m⌋=(x.2.val:ℤ) ∧ ¬ rejects m T (slope x.1) w := by
  simp [accepted,passes,rejects]

lemma count_color (b : tiny w) (θ : Axis → Fin (colors m)) :
    avg (fun k => yes (accepted m T w (θ,k))) =
    (1-yes (rejects m T (slope θ) w)) / colors m := by
  obtain ⟨j,l⟩ := lookup b θ
  rw [avg,Fintype.card_fin]
  congr 1
  rw [sum_eq_single j]
  · by_cases h : rejects m T (slope θ) w <;> simp [yes,passed_iff,h,l]
  · intro k _ n
    apply no_of
    intro a
    exact n (Fin.ext (Int.ofNat_inj.mp (((passed_iff _).mp a).1.symm.trans l)))
  simp

lemma complement {α : Type} [Fintype α] [Nonempty α] {F : α → ℝ} {D : ℕ}
    (v : avg F ≤ 1/2) : 1/(2*(D:ℝ)) ≤ avg (fun θ => (1-F θ)/(D:ℝ)) := by
  have q : avg (fun θ => 1-F θ) = 1-avg F := by
    simp only [avg,sum_sub_distrib,sub_div,sum_const,card_univ,nsmul_eq_mul,mul_one,
      div_self (by positivity : (Fintype.card α:ℝ) ≠ 0)]
  rw [← div_div]
  simp only [div_eq_mul_inv,avg_right,q]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma prod_solo {α β : Type} [Fintype α] [Fintype β] [Nonempty α] {F : α → ℝ} {D : ℕ}
    (u : avg F ≤ 1/2) (g : α × β → ℝ) (e : ∀ i, avg (fun j => g (i,j)) = (1-F i)/D) :
    1/(2*(D:ℝ)) ≤ avg g := by
  rw [avg_prod]
  exact (complement (D:=D) u).trans_eq (avg_congr fun i => (e i).symm)

set_option maxHeartbeats 180000 in
theorem solo (b : tiny w) (p : 0 < T) (s : 108*T^3 ≤ (m:ℝ)^4) :
    1/(2*(colors m:ℝ)) ≤ avg (fun x : Draw m => yes (accepted m T w x)) := by
  have a := Nat.pos_of_ne_zero (NeZero.ne m)
  have g : 1 ≤ (m:ℝ) := by exact_mod_cast a
  have r := reject_bound (J:=colors m) (ι:=DigitIndex) (m:=(m:ℝ)) g p (mesh a).1 w
  have l : 54*T^3/(m:ℝ)^4 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];linarith
  let F (θ : Axis → Fin (colors m)) := yes (rejects m T (slope θ) w)
  have h : avg F ≤ 1/2 := r.trans l
  exact prod_solo (α:=Axis → Fin (colors m)) (β:=Fin (colors m)) (F:=F)
    (D:=colors m) h (fun x => yes (accepted m T w x)) (fun i => count_color (m:=m) (T:=T) b i)

end
end Heal.Split.Sample

/-! ## ScaleF -/

namespace Heal.Split.Sample
noncomputable section

variable {r m q : ℕ} {s : Params r}

lemma box_lower (u : Uniform s m) :
    r^156*s.F^3*m^4 ≤ 8*(Project.boxSide r m s.F)^3 ∧ 2 ≤ Project.boxSide r m s.F := by
  let x := (r:ℝ)^52*s.F*(m:ℝ)^(4/3:ℝ)
  let N := Project.boxSide r m s.F
  have d := s.large
  have f : 0 < s.F := by rw [u.volume];exact pow_pos u.pos _
  have a : (2:ℝ) ≤ (r:ℝ)^52 :=
    (show (2:ℝ) ≤ r by exact_mod_cast (show 2 ≤ r by omega)).trans
      (le_self_pow₀ (by exact_mod_cast (show 1≤r by omega)) (by decide))
  have b : (1:ℝ) ≤ s.F := by exact_mod_cast f
  have c : (1:ℝ) ≤ (m:ℝ)^(4/3:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast u.pos) (by norm_num)
  have v : 2 ≤ x := a.trans ((le_mul_of_one_le_right (by positivity) b).trans
    (le_mul_of_one_le_right (by positivity) c))
  have k : 2 ≤ N := Nat.le_floor (by simpa using v)
  have t : x ≤ 2*(N:ℝ) := by
    have e : x < (N:ℝ)+1 := Nat.lt_floor_add_one x
    linarith
  have g := pow_le_pow_left₀ (by unfold x;positivity) t 3
  unfold x at g
  rw [mul_pow,mul_pow,← pow_mul,← Real.rpow_mul_natCast (Nat.cast_nonneg m),
    show (4/3:ℝ)*(↑(3:ℕ):ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,mul_pow] at g
  exact ⟨by exact_mod_cast g,k⟩

def spacing (N h q : ℕ) : ℝ := (N:ℝ)/((h*q:ℕ):ℝ)

lemma width_control (u : Uniform s m) (a : r^34 ≤ q) :
    0 < spacing (Project.boxSide r m s.F) s.h q ∧
    108 * spacing (Project.boxSide r m s.F) s.h q ^3 ≤ (m:ℝ)^4 := by
  have d := s.large
  have z : 0 < r := by omega
  have pos := (pow_pos z 34).trans_le a
  have l := (box_lower u).2
  have n : 0 < Project.boxSide r m s.F := by omega
  have j : 0<s.h := Nat.mul_pos z s.Lpos
  unfold spacing
  refine ⟨by positivity,?_⟩
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have b : 5*r^52*s.F ≤ s.h*q := by
    apply le_trans _ (Nat.mul_le_mul u.modulus.1 a)
    rw [u.volume]
    calc
      _ ≤ 180^7*r^52*m^17 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by ring
  have k : 108*Project.boxSide r m s.F ^3 ≤ m^4*(s.h*q)^3 := by
    calc
      _ ≤ 125*(r^156*s.F^3*m^4) := Nat.mul_le_mul (by decide) (Project.cube_bound ..)
      _ = m^4*(5*r^52*s.F)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 3)
  exact_mod_cast k

end
end Heal.Split.Sample

/-! ## CoprimeF -/

namespace Heal.Split.Sample
open Finset
open scoped Classical
noncomputable section

lemma harmonic_sq (n : ℕ) (u : 2 ≤ n) :
    ∑ j ∈ Icc 2 n, ((n:ℝ)/j)^2 ≤ 3/4*(n:ℝ)^2 := by
  have h (k : ℕ) (w : 2 ≤ k) :
      ∑ j ∈ Icc 2 k, ((n:ℝ)/j)^2 ≤ 3/4*(n:ℝ)^2 - (n:ℝ)^2/k := by
    induction k, w using Nat.le_induction with
    | base => norm_num;linarith
    | succ k w ih =>
      rw [show Icc 2 (k+1) = insert (k+1) (Icc 2 k) from by ext;simp;omega,
        sum_insert (by simp),Nat.cast_add,Nat.cast_one]
      linarith [decay n k (by omega)]
  exact (h n u).trans (sub_le_self _ (by positivity))

def tile (n : ℕ) := Icc 1 n ×ˢ Icc 1 n
def good (n : ℕ) := (tile n).filter (fun a => a.1.Coprime a.2)
def badAt (n d : ℕ) := (Icc 1 (n/d) ×ˢ Icc 1 (n/d)).image (fun t => (d*t.1,d*t.2))
lemma cover_bad (n : ℕ) : tile n \ good n ⊆ (Icc 2 n).biUnion (badAt n) := by
  intro a e
  obtain ⟨v,w⟩ := mem_sdiff.mp e
  obtain ⟨⟨b,c⟩,g,h⟩ := (show (1≤a.1 ∧ a.1≤n) ∧ 1≤a.2 ∧ a.2≤n by
    simpa [tile] using v)
  let d := a.1.gcd a.2
  have u : d ≠ 1 := fun l => w (mem_filter.mpr ⟨v,l⟩)
  have p : 0<d := Nat.gcd_pos_of_pos_left _ b
  have f : d ∣ a.1 := Nat.gcd_dvd_left ..
  have t : d ∣ a.2 := Nat.gcd_dvd_right ..
  refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨by omega,(Nat.le_of_dvd b f).trans c⟩,?_⟩
  refine mem_image.mpr ⟨(a.1/d,a.2/d),mem_product.mpr ⟨mem_Icc.mpr ⟨?_,Nat.div_le_div_right c⟩,
    mem_Icc.mpr ⟨?_,Nat.div_le_div_right h⟩⟩,Prod.ext (Nat.mul_div_cancel' f) (Nat.mul_div_cancel' t)⟩
  · exact Nat.div_pos (Nat.le_of_dvd b f) p
  exact Nat.div_pos (Nat.le_of_dvd g t) p

lemma many_pairs (n : ℕ) (u : 2 ≤ n) : n^2 ≤ 4*(good n).card := by
  have l : (tile n \ good n).card ≤ ∑ d ∈ Icc 2 n, (n/d)^2 := by
    apply (card_le_card (cover_bad n)).trans
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro d _
    exact card_image_le.trans_eq (by simp [Nat.card_Icc,pow_two])
  have e : (↑(∑ d ∈ Icc 2 n, (n/d)^2 : ℕ):ℝ) ≤ 3/4*(n:ℝ)^2 := by
    rw [Nat.cast_sum]
    apply le_trans _ (harmonic_sq n u)
    apply sum_le_sum
    intro d a
    have p : 0<d := by have := (mem_Icc.mp a).1;omega
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self n d)) 2
  have q : 4*(∑ d ∈ Icc 2 n, (n/d)^2) ≤ 3*n^2 := by
    exact_mod_cast (show 4*(↑(∑ d ∈ Icc 2 n, (n/d)^2 : ℕ):ℝ) ≤ 3*(n:ℝ)^2 by linarith)
  have i := card_sdiff_add_card_eq_card (show good n ⊆ tile n from filter_subset ..)
  rw [show (tile n).card=n^2 by simp [tile,Nat.card_Icc,pow_two]] at i
  omega

end
end Heal.Split.Sample

/-! ## Eligible -/

namespace Heal.Split.Sample
open Finset Count
open scoped Classical
noncomputable section

def eligible (N : ℕ) := (box (2*N)).filter (Project.Box N)
lemma eligible_iff {N : ℕ} {x : V} : x ∈ eligible N ↔ Project.Box N x := by
  rw [eligible,mem_filter,mem_box,ht_le]
  refine ⟨And.right,fun b => ⟨?_,b⟩⟩
  unfold Project.Box at b
  omega

def column (u : (ℕ × ℕ) × ℕ) : V := ⟨u.1.1,u.1.2,u.2⟩

lemma eligible_count (N : ℕ) (h : 3 ≤ N) : N^3 ≤ 16*(eligible N).card := by
  let T := good (N-1) ×ˢ Ico N (2*N)
  have g : T.image column ⊆ eligible N := by
    apply image_subset_iff.mpr
    rintro ⟨⟨a,b⟩,c⟩ v
    obtain ⟨e,p⟩ := mem_product.mp v
    obtain ⟨l,q⟩ := mem_filter.mp e
    have z : a.gcd b = 1 := q
    have w := Nat.gcd_eq_gcd_ab a b
    rw [z,Nat.cast_one] at w
    obtain ⟨s,t⟩ := mem_product.mp l
    have u : 1 ≤ a ∧ a ≤ N-1 := mem_Icc.mp s
    have v : 1 ≤ b ∧ b ≤ N-1 := mem_Icc.mp t
    have r : N ≤ c ∧ c < 2*N := mem_Ico.mp p
    apply eligible_iff.mpr
    refine ⟨⟨Nat.gcdA a b,Nat.gcdB a b,0,?_⟩,?_⟩
    · simp only [column]
      linear_combination -w
    simp only [column]
    omega
  have i : Function.Injective column := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩ e
    simpa [column,and_assoc] using e
  have b := card_le_card g
  rw [card_image_of_injective _ i] at b
  have u : T.card = (good (N-1)).card*N := by simp [T,Nat.card_Ico,show 2*N-N=N by omega]
  rw [u] at b
  calc
    _ = N^2*N := by ring
    _ ≤ (2*(N-1))^2*N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 4*(N-1)^2*N := by ring
    _ ≤ 4*(4*(good (N-1)).card)*N := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (many_pairs _ (by omega)))
    _ = 16*((good (N-1)).card*N) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ b

end
end Heal.Split.Sample

/-! ## Transit -/

namespace Heal.Split.Sample
open Action Finset
open scoped Classical
noncomputable section

lemma prim_cast {p : ℕ} [Fact p.Prime] {x : Col ℤ} (g : Prim x) : cast p x ≠ ⟨0,0,0⟩ := by
  intro e
  obtain ⟨a,b,c,h⟩ := g
  have v := congrArg (fun z : ℤ => (z:ZMod p)) h
  simp only [cast,Col.mk.injEq] at e
  simp [e.1,e.2.1,e.2.2] at v

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)
lemma combine_col {x y : Col ℤ} (v : ∀ j, cast (place s j) x=cast (place s j) y) :
    cast s.h x = cast s.h y := by
  simp only [cast,Col.mk.injEq,ZMod.intCast_eq_intCast_iff_dvd_sub] at v ⊢
  exact ⟨s.hdvd.mpr ⟨(v none).1,fun j => (v (some j)).1⟩,
    s.hdvd.mpr ⟨(v none).2.1,fun j => (v (some j)).2.1⟩,
    s.hdvd.mpr ⟨(v none).2.2,fun j => (v (some j)).2.2⟩⟩

lemma transitive {x y : Col ℤ} (g : ∀ j, cast (place s j) x ≠ ⟨0,0,0⟩) (f : Prim y) :
    ∃ G : SL (ZMod s.h), mult G.val (cast s.h x) = cast s.h y := by
  choose G h using fun j => send_single (g j) (prim_cast f)
  obtain ⟨H,e⟩ := glue_mat s (fun j => (G j).val)
  have d := one_mod s H fun j => by rw [det_cast];simp only [e,(G j).property]
  rw [det_cast] at d
  refine ⟨⟨modFrame s.h H,d⟩,?_⟩
  change mult (fun i => cast s.h (H i)) _ = _
  rw [← shift_cast]
  apply combine_col s
  intro j
  rw [shift_cast]
  simp only [e,h]

lemma single_avg {K : Type} [CommRing K] [Fintype K] {x y : Col K}
    (e : ∃ G : SL K, mult G.val x = y) :
    1/(Fintype.card K:ℝ)^3 ≤ avg (fun G : SL K => yes (mult G.val x=y)) := by
  let X : Frame K := fun _ => x
  let Y : Frame K := fun _ => y
  obtain ⟨G,v⟩ := e
  have w := (mem_orbit X Y).mpr ⟨G,funext fun _ => v⟩
  have t (g : SL K) : act g.val X=Y ↔ mult g.val x=y :=
    ⟨fun z => congrFun z 0,fun z => funext fun _ => z⟩
  have b : (Action.orbit X).card ≤ (Fintype.card K)^3 := by
    let f : Col K → Frame K := fun z _ => z
    have u : Action.orbit X ⊆ univ.image f := by
      intro Z q
      obtain ⟨g,rfl⟩ := (mem_orbit ..).mp q
      exact mem_image.mpr ⟨mult g.val x,mem_univ _,rfl⟩
    exact (card_le_card u).trans (card_image_le.trans_eq (by
      rw [card_univ,Fintype.card_congr asTriple,Fintype.card_prod,Fintype.card_prod];ring))
  have l : avg (fun g : SL K => yes (mult g.val x=y)) =
      (1:ℝ)/(Action.orbit X).card := by
    simpa only [t,if_pos w,yes,avg] using on_mean X Y 1
  rw [l]
  exact one_div_le_one_div_of_le (by exact_mod_cast orbit_pos X) (by exact_mod_cast b)

end
end Heal.Split.Sample

/-! ## Graph -/

namespace Heal.Split.Sample
open Action Finset
open scoped Classical
noncomputable section

lemma avg_change {α : Type} (I J : Fintype α) (f : α → ℝ) :
    @avg α I f = @avg α J f := by rw [Subsingleton.elim I J]

lemma avg_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℝ) :
    avg (fun x : α × β => f x.1) = avg f := by
  rw [avg_prod];simp only [avg_const]

lemma avg_snd {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (f : β → ℝ) :
    avg (fun x : α × β => f x.2) = avg f := by
  rw [avg_prod];simp only [avg_const]

lemma avg_eq {α : Type} [Fintype α] (x : α) :
    avg (fun y => yes (y=x)) = 1/(Fintype.card α:ℝ) := by
  simp [avg,yes]

abbrev Chart (K : Type) [CommRing K] := SL K × Col K
def shift {K : Type} [CommRing K] (u v : Col K) : Col K :=
  ⟨u.a+v.a,u.u+v.u,u.v+v.v⟩
def transform {K : Type} [CommRing K] (g : Chart K) (x : Col K) :=
  shift g.2 (mult g.1.val x)
def chartTest {K : Type} [CommRing K] (f : K → K → K) (g : Chart K) (x : Col K) :=
  let y := transform g x
  y.v = f y.a y.u

lemma graph_mean {K : Type} [CommRing K] [Fintype K] (f : K → K → K) (x : Col K) :
    avg (fun g : Chart K => yes (chartTest f g x)) = 1/(Fintype.card K:ℝ) := by
  rw [avg_prod]
  apply Eq.trans _ (avg_const (α:=SL K) _)
  apply avg_congr
  intro G
  rw [← avg_equiv (asTriple (K:=K)).symm,avg_prod]
  apply Eq.trans _ (avg_const (α:=K) _)
  apply avg_congr
  intro a
  rw [avg_prod]
  apply Eq.trans _ (avg_const (α:=K) _)
  apply avg_congr
  intro b
  let y := mult G.val x
  apply Eq.trans _ (avg_eq (f (a+y.a) (b+y.u) - y.v))
  apply avg_congr
  intro c
  change yes (c+y.v=f (a+y.a) (b+y.u)) = _
  rw [eq_sub_iff_add_eq]

lemma cap_mean {q : ℕ} [NeZero q] (f : ZMod q → ZMod q → ZMod q) (x : Col (ZMod q)) :
    avg (fun g : Chart (ZMod q) => yes (chartTest f g x)) = 1/(q:ℝ) := by
  have h := graph_mean f x
  rw [ZMod.card] at h
  exact (avg_change _ _ _).trans h

end
end Heal.Split.Sample

/-! ## Assign -/

namespace Heal.Split.Sample
open Action Finset
open scoped Classical
noncomputable section

variable {r m : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r) (S : Finset (ZMod r))
abbrev Label (S : Finset (ZMod r)) := ↥S × ↥S
def label (u : Label S) : Point (ZMod r) := (u.1.val,u.2.val)
def valid (k : s.Key S) := s.Admissible t (label S k.1) k.2
def admitted := univ.filter (valid s t S)
def link (y : Col ℤ) (k : s.Key S) (G : SL (ZMod s.h)) :=
  mult G.val (s.encode t S k) = cast s.h y

lemma many_admitted (h : Uniform s m) (b : 160000 ≤ r) (a : Alphabet S) :
    S.card^2*s.F ≤ 40^7*(admitted s t S).card := by
  let L : Label S → Finset s.Word := fun k => s.safe t (label S k)
  have p (k : Label S) : s.F ≤ 40^7*(L k).card :=
    h.density b a (p:=label S k) ⟨k.1.property,k.2.property⟩ t
  have j : (∑ k, (L k).card) ≤ (admitted s t S).card := by
    rw [admitted,Select.ind]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro k _
    have e : L k ⊆ univ.filter (fun w => valid s t S (k,w)) := by
      intro w v
      exact mem_filter.mpr ⟨mem_univ _,s.safe_admissible t v⟩
    simpa only [Select.ind] using card_le_card e
  have g := sum_le_sum (s:=univ) (fun k _ => p k)
  rw [sum_const,smul_eq_mul,card_univ,← mul_sum] at g
  simp only [Label,Fintype.card_prod,Fintype.card_coe,← pow_two] at g
  exact g.trans (Nat.mul_le_mul_left _ j)

lemma link_unique (a : Alphabet S) {G : SL (ZMod s.h)} {y : Col ℤ} {u v : s.Key S}
    (l : link s t S y u G) (f : link s t S y v G) : u=v :=
  s.injective t S a (mul_inj G (l.trans f.symm))

lemma linked (a : Alphabet S) (k : s.Key S) {y : Col ℤ} (p : Prim y) :
    1/(s.h:ℝ)^3 ≤ avg (fun G => yes (link s t S y k G)) := by
  have v : ∀ j, cast (place s j) (s.source t (label S k.1) k.2) ≠ ⟨0,0,0⟩ :=
    good_source s t (s.realizes t (fun _ => label S k.1) (fun j _ => k.2 j))
      (fun _ => a.nz k.1.1.property) (fun _ => a.nz k.1.2.property)
  have h := single_avg (transitive s v p)
  rw [ZMod.card] at h
  exact h.trans_eq (avg_change _ _ _)

end
end Heal.Split.Sample

/-! ## Joint -/

namespace Heal.Split.Sample
open Finset
open scoped Classical
noncomputable section

abbrev Toss (α β κ δ : Type) := α × β × (κ → δ)

variable {α β κ δ γ : Type}
def seen (T : Finset γ) (matchAt : γ → α → Prop) (cap : β → Prop)
    (key : γ → κ) (test : γ → δ → Prop) (z : Toss α β κ δ) :=
  ∃ i ∈ T, matchAt i z.1 ∧ cap z.2.1 ∧ test i (z.2.2 (key i))

lemma one_source (T : Finset γ) (matchAt : γ → α → Prop) (cap : β → Prop)
    (key : γ → κ) (test : γ → δ → Prop)
    (e : ∀ x i j, matchAt i x → matchAt j x → i=j) (z : Toss α β κ δ) :
    yes (seen T matchAt cap key test z) =
    ∑ i ∈ T, yes (matchAt i z.1) * (yes (cap z.2.1) * yes (test i (z.2.2 (key i)))) := by
  simp only [← yes_and]
  by_cases h : seen T matchAt cap key test z
  · rw [yes_of h]
    obtain ⟨i,p,q,r⟩ := h
    rw [sum_eq_single i,yes_of ⟨q,r⟩]
    · intro j _ l
      exact no_of fun t => l (e z.1 j i t.1 q)
    simp [p]
  rw [no_of h]
  exact (sum_eq_zero fun i v => no_of fun w => h ⟨i,v,w⟩).symm

variable [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ] [Fintype δ]

lemma product_law (f : α → ℝ) (g : β → ℝ) (h : (κ → δ) → ℝ) :
    avg (fun x : Toss α β κ δ => f x.1 * (g x.2.1 * h x.2.2)) =
      avg f * (avg g * avg h) := by
  rw [avg_prod]
  simp only [avg_mul]
  rw [avg_right,avg_prod]
  simp only [avg_mul,avg_right]

theorem first_law [Nonempty δ] (T : Finset γ) (matchAt : γ → α → Prop) (cap : β → Prop)
    (key : γ → κ) (test : γ → δ → Prop)
    (e : ∀ x i j, matchAt i x → matchAt j x → i=j) :
    avg (fun z => yes (seen T matchAt cap key test z)) =
      ∑ i ∈ T, avg (fun x => yes (matchAt i x)) *
        (avg (fun y => yes (cap y)) * avg (fun d => yes (test i d))) := by
  simp only [one_source T matchAt cap key test e]
  rw [avg_sum]
  apply sum_congr rfl
  intro i _
  rw [← avg_one (key i) (fun d => yes (test i d))]
  exact product_law (fun x => yes (matchAt i x)) (fun y => yes (cap y))
    (fun g => yes (test i (g (key i))))

end
end Heal.Split.Sample

/-! ## Draw -/

namespace Heal.Split.Sample
open Action Finset
open scoped Classical
noncomputable section

abbrev Tag (r q : ℕ) := Point (ZMod r) × Col (ZMod q)
abbrev Seeds {r : ℕ} (s : Params r) (q m : ℕ) :=
  Toss (SL (ZMod s.h)) (Chart (ZMod q)) (Tag r q) (Draw m)
abbrev Form (q : ℕ) := ZMod q → ZMod q → ZMod q

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r) (S : Finset (ZMod r))
    {q m : ℕ} (f : Form q) (N : ℕ)

def tag (q : ℕ) (y : Col ℤ) (k : s.Key S) : Tag r q := (label S k.1,cast q y)
def trial (q m : ℕ) (y : Col ℤ) (k : s.Key S) :=
  accepted m (spacing N s.h q) (testVec s m N k.2 y)

def success (m : ℕ) (y : Col ℤ) :=
  seen (admitted s t S) (link s t S y) (fun g => chartTest f g (cast q y))
    (tag s S q y) (trial s S N q m y)

def result (m : ℕ) (z : Seeds s q m) :=
  (eligible N).filter (fun y => success s t S f N m y z)

variable [NeZero q] [NeZero m]

theorem prob (a : Alphabet S) (y : Col ℤ) :
    avg (fun z => yes (success s t S f N m y z)) =
    ∑ k ∈ admitted s t S, avg (fun G => yes (link s t S y k G)) *
      (1/(q:ℝ) * avg (fun x => yes (trial s S N q m y k x))) := by
  unfold success
  rw [first_law _ (link s t S y) _ _ _ (fun _ _ _ => link_unique s t S a),cap_mean]

theorem expected (a : Alphabet S) :
    avg (fun z : Seeds s q m => ((result s t S f N m z).card:ℝ)) =
    ∑ y ∈ eligible N, ∑ k ∈ admitted s t S, avg (fun G => yes (link s t S y k G)) *
      (1/(q:ℝ) * avg (fun x => yes (trial s S N q m y k x))) := by
  simp only [result,← sum_yes]
  rw [avg_sum]
  exact sum_congr rfl fun y _ => prob s t S f N a y

end
end Heal.Split.Sample

/-! ## Pop -/

namespace Heal.Split.Sample
open Finset
open scoped Classical
noncomputable section

def debit : ℕ := 180^2 * (23040^7)^3 * 2 * 800 * 8 * 16 * 40^7 * 2

lemma debit_pos : 0 < debit := by unfold debit;positivity

variable {r m q : ℕ} [hr : Fact r.Prime] {s : Params r} {S : Finset (ZMod r)}

omit hr in
lemma scale_arith (u : Uniform s m) (b : q ≤ 2*r^34)
    (d : r-1 ≤ 90*S.card) :
    Project.pop r m s.F * (s.h^3*q*(2*colors m)) ≤
      debit * (Project.boxSide r m s.F)^3 * (S.card^2*s.F) / (16*40^7) := by
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  have j : r ≤ 180*S.card := by have := s.large;omega
  have v : s.h ≤ 23040^7*r^18*s.F := u.modulus.2.trans_eq (by rw [u.volume];ring)
  have w := Nat.mul_le_mul (Nat.pow_le_pow_left v 3) b
  let D := (23040^7)^3 * 2 * 800 * 2 * 16 * 40^7
  calc
    _ ≤ Project.pop r m s.F*((23040^7*r^18*s.F)^3*(2*r^34)*(2*colors m))*(16*40^7) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ w))
    _ = D * s.F * (r^2 * (r^156*s.F^3*m^4)) := by unfold D Project.pop colors;ring
    _ ≤ D * s.F * ((180*S.card)^2 * (8*(Project.boxSide r m s.F)^3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left j 2) (box_lower u).1)
    _ = _ := by unfold D debit;ring

lemma pop_count (u : Uniform s m) (a : Alphabet S) (e : 160000 ≤ r)
    (b : q ≤ 2*r^34) (d : r-1 ≤ 90*S.card) (t : Code r) :
    Project.pop r m s.F * (s.h^3*q*(2*colors m)) ≤
      debit * (eligible (Project.boxSide r m s.F)).card * (admitted s t S).card := by
  let N := Project.boxSide r m s.F
  have g : 3 ≤ N := by
    have l := (box_lower u).1
    have p := u.pos
    have c : 0 < s.F := by rw [u.volume];positivity
    have k : r ≤ r^156*s.F^3*m^4 := (Nat.le_self_pow (by decide) _).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos c _)).trans (Nat.le_mul_of_pos_right _ (pow_pos p _)))
    have x : r ≤ 8*N^3 := k.trans l
    by_contra! o
    have i : N^3 ≤ 2^3 := Nat.pow_le_pow_left (by omega) _
    omega
  have v := (Nat.le_div_iff_mul_le (by decide : 0<16*40^7)).mp (scale_arith u b d)
  apply le_of_mul_le_mul_right _ (by decide : 0<16*40^7)
  apply v.trans
  calc
    _ ≤ debit * (16*(eligible N).card) * (40^7*(admitted s t S).card) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (eligible_count N g)) (many_admitted s t S u e a)
    _ = _ := by unfold N;ring

end
end Heal.Split.Sample

/-! ## First -/

namespace Heal.Split.Sample
open Action Finset
open scoped Classical
noncomputable section

lemma normalize_first {p h q K n t : ℕ} (hp : 0 < h) (qp : 0 < q) (kp : 0<K)
    (g : p*(h^3*q*(2*K)) ≤ debit*n*t) :
    (1/(debit:ℝ))*p ≤ n*(t*((1/(h:ℝ)^3)*(1/q*(1/(2*(K:ℝ))))) : ℝ) := by
  have d := debit_pos
  have l : (p:ℝ)*((h:ℝ)^3*q*(2*(K:ℝ))) ≤ (debit:ℝ)*n*t := by exact_mod_cast g
  rw [one_div]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

variable {r m q : ℕ} [hr : Fact r.Prime] [NeZero m] [NeZero q]
    {s : Params r} {S : Finset (ZMod r)}

theorem first_moment (u : Uniform s m) (a : Alphabet S) (e : 160000 ≤ r)
    (v : r^34 ≤ q) (b : q ≤ 2*r^34) (d : r-1 ≤ 90*S.card) (t : Code r) (f : Form q) :
    (1/(debit:ℝ))*Project.pop r m s.F ≤
      avg (fun z : Seeds s q m => ((result s t S f (Project.boxSide r m s.F) m z).card:ℝ)) := by
  rw [expected s t S f _ a]
  have p := Nat.mul_pos hr.out.pos s.Lpos
  have l := (pow_pos hr.out.pos 34).trans_le v
  obtain ⟨i,j⟩ := width_control u v
  apply (normalize_first p l (colors_pos u.pos) (pop_count u a e b d t)).trans
  let N := Project.boxSide r m s.F
  let w := 1/(s.h:ℝ)^3*(1/q*(1/(2*(colors m:ℝ))))
  apply le_trans (b:=∑ _ ∈ eligible N, ∑ _ ∈ admitted s t S, w)
  · simp only [sum_const,nsmul_eq_mul];exact le_rfl
  apply sum_le_sum
  intro y h
  have r := eligible_iff.mp h
  apply sum_le_sum
  intro k _
  have x := solo (m:=m) (small_vec u r k.2) i j
  exact mul_le_mul (linked s t S a k r.1)
    (mul_le_mul_of_nonneg_left x (by positivity)) (by positivity)
    ((by positivity : (0:ℝ) ≤ 1/(s.h:ℝ)^3).trans (linked s t S a k r.1))

end
end Heal.Split.Sample

/-! ## CountBad -/

namespace Heal.Split.Sample
open Action Finset Count
open scoped Classical
noncomputable section

def family (N τ : ℕ) : Finset Mat :=
  (cage (2*N) (2*N) (2*N)).filter fun Y =>
    inBox N Y ∧ Function.Injective Y ∧ |det Y| ≤ (τ:ℤ)

lemma family_iff {N τ : ℕ} {Y : Mat} :
    Y ∈ family N τ ↔ inBox N Y ∧ Function.Injective Y ∧ |det Y| ≤ (τ:ℤ) := by
  rw [family,mem_filter,mem_cage]
  have g (X : Mat) (h : inBox N X) (i : Fin 3) : ht (X i) ≤ 2*N :=
    (mem_box.mp (mem_filter.mp (eligible_iff.mpr (h i))).1)
  exact ⟨And.right,fun h => ⟨⟨g _ h.1 0,g _ h.1 1,g _ h.1 2⟩,h⟩⟩

theorem count_bad (N τ : ℕ) (P : V → Prop) [DecidablePred P] :
    ((Select.bad ((eligible N).filter P) τ).card:ℝ) =
    ∑ Y ∈ family N τ, yes (∀ i, P (Y i)) := by
  let S := (eligible N).filter P
  let f (Y : Row ↥S) : Mat := fun i => (Y i).val
  have t : Function.Injective f := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  have u : (Select.bad S τ).image f = (family N τ).filter (fun Y => ∀ i, P (Y i)) := by
    ext Y
    constructor
    · intro y
      obtain ⟨X,h,rfl⟩ := mem_image.mp y
      obtain ⟨i,b⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨family_iff.mpr
        ⟨fun j => eligible_iff.mp (mem_filter.mp (X j).property).1,
          fun _ _ e => i (Subtype.ext e),b⟩,fun j => (mem_filter.mp (X j).property).2⟩
    intro y
    obtain ⟨h,g⟩ := mem_filter.mp y
    obtain ⟨b,i,v⟩ := family_iff.mp h
    let X : Row ↥S := fun j => ⟨Y j,mem_filter.mpr ⟨eligible_iff.mpr (b j),g j⟩⟩
    exact mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,fun _ _ e => i (congrArg Subtype.val e),v⟩,rfl⟩
  rw [sum_yes,← u,card_image_of_injective _ t]

end
end Heal.Split.Sample

/-! ## ThreeLaw -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section

variable {K α β δ : Type} [CommRing K] [Fintype β] [Fintype δ]
    {E : α → Col K} (Y : Frame K) (A : Row α → Prop) (C : β → Prop) (D : Row α → δ → Prop)

def allThree (E : α → Col K) (Y : Frame K) (A : Row α → Prop) (C : β → Prop)
    (D : Row α → δ → Prop) (z : SL K × β × δ) :=
  ∃ x, A x ∧ act z.1.val (E ∘ x) = Y ∧ C z.2.1 ∧ D x z.2.2

lemma after_action (i : Function.Injective E) (G : SL K) :
    avg (fun t : β × δ => yes (allThree E Y A C D (G,t))) =
      scoreAt E Y A (fun x => avg (fun g => yes (C g)) * avg (fun d => yes (D x d))) G := by
  unfold scoreAt
  split
  · rename_i h
    obtain ⟨a,b⟩ := h.choose_spec
    have q (t : β × δ) : allThree E Y A C D (G,t) ↔ C t.1 ∧ D h.choose t.2 := by
      constructor
      · rintro ⟨x,_,k,d,f⟩
        have l : x=h.choose := funext fun j => i (congrFun (act_inj G (k.trans b.symm)) j)
        exact ⟨d,l ▸ f⟩
      exact fun t => ⟨_,a,b,t⟩
    simp only [q,yes_and]
    rw [avg_prod]
    simp only [avg_mul,avg_right]
  rename_i h
  have q (t : β × δ) : ¬ allThree E Y A C D (G,t) := by
    rintro ⟨x,a,b,_⟩
    exact h ⟨x,a,b⟩
  simp only [no_of (q _),avg,sum_const_zero,zero_div]

variable [Fintype K] [Fintype α]

def weight (E : α → Col K) (Y : Frame K) (A : Row α → Prop) (C : β → Prop)
    (D : Row α → δ → Prop) (x : Row α) : ℝ :=
  if A x ∧ Y ∈ Action.orbit (E ∘ x) then
    (avg (fun g => yes (C g)) * avg (fun d => yes (D x d))) / (Action.orbit (E ∘ x)).card
  else 0

theorem three_law (i : Function.Injective E) :
    avg (fun z => yes (allThree E Y A C D z)) = ∑ x : Row α, weight E Y A C D x := by
  rw [avg_prod]
  simp only [after_action Y A C D i]
  rw [avg,average i]
  apply sum_congr rfl
  intro x _
  by_cases f : A x <;> by_cases g : Y ∈ Action.orbit (E ∘ x) <;> simp [weight,f,g]

end
end Heal.Split.Sample

/-! ## Exact -/

namespace Heal.Split.Sample
open Finset Action Count
open scoped Classical
noncomputable section

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r) (S : Finset (ZMod r))
    {q : ℕ} (f : Form q) (N m : ℕ)

def capThree (Y : Mat) (g : Chart (ZMod q)) := ∀ i, chartTest f g (cast q (Y i))
def lastThree (q : ℕ) (Y : Mat) (x : Row (s.Key S)) (g : Tag r q → Draw m) :=
  ∀ i, trial s S N q m (Y i) (x i) (g (tag s S q (Y i) (x i)))

lemma equivalence (Y : Mat) (z : Seeds s q m) :
    (∀ i, success s t S f N m (Y i) z) ↔
      allThree (s.encode t S) (modFrame s.h Y) (permitted s t S)
        (capThree f Y) (lastThree s S N m q Y) z := by
  constructor
  · intro h
    unfold success seen at h
    choose x g b c d using h
    exact ⟨x,fun i => (mem_filter.mp (g i)).2,funext b,c,d⟩
  rintro ⟨x,a,b,c,d⟩ i
  exact ⟨x i,mem_filter.mpr ⟨mem_univ _,a i⟩,congrFun b i,c i,d i⟩

variable [NeZero q]
def term (Y : Mat) (x : Row (s.Key S)) :=
  weight (s.encode t S) (modFrame s.h Y) (permitted s t S)
    (capThree f Y) (lastThree s S N m q Y) x

def total (τ : ℕ) := ∑ Y ∈ family N τ, ∑ x, term s t S f N m Y x

theorem triple_prob (a : Alphabet S) (Y : Mat) :
    avg (fun z => yes (∀ i, success s t S f N m (Y i) z)) =
      ∑ x, term s t S f N m Y x := by
  simp only [equivalence]
  have v := three_law (modFrame s.h Y) (permitted s t S) (capThree f Y) (lastThree s S N m q Y)
    (s.injective t S a)
  exact (avg_change _ _ _).trans v

theorem triple_total (a : Alphabet S) (τ : ℕ) :
    avg (fun z : Seeds s q m => ((Select.bad (result s t S f N m z) τ).card:ℝ)) =
      total s t S f N m τ := by
  have h (z : Seeds s q m) :
      ((Select.bad (result s t S f N m z) τ).card:ℝ) =
        ∑ Y ∈ family N τ, yes (∀ i, success s t S f N m (Y i) z) :=
    count_bad N τ (fun y => success s t S f N m y z)
  simp only [h]
  rw [avg_sum,total]
  exact sum_congr rfl fun Y _ => triple_prob s t S f N m a Y

end
end Heal.Split.Sample

/-! ## MassF -/

namespace Heal.Split.Sample
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] (F : α → β)
def mass (y : β) := avg (fun a => yes (F a = y))
def support := univ.image F

lemma avg_nn {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun a _ => h a) (by positivity)

lemma mass_nn (y : β) : 0 ≤ mass F y := avg_nn fun _ => yes_nn _

lemma push (g : β → ℝ) :
    (∑ y ∈ support F, mass F y * g y) = avg (fun a => g (F a)) := by
  simp only [mass,← avg_right,← avg_sum]
  apply avg_congr
  intro a
  rw [support,sum_eq_single_of_mem (F a) (mem_image_of_mem F (mem_univ a))]
  · rw [yes_of rfl,one_mul]
  intro b _ v
  rw [no_of (Ne.symm v),zero_mul]

lemma mass_one [Nonempty α] : ∑ y ∈ support F, mass F y = 1 := by
  simpa only [mul_one,avg_const] using push F (fun _ => 1)

lemma avg_witness [Nonempty α] {f : α → ℝ} {C : ℝ} (h : avg f ≤ C) :
    ∃ a, f a ≤ C := by
  obtain ⟨a,_,u⟩ := exists_min_image univ f univ_nonempty
  exact ⟨a,(avg_const_le (fun b => u b (mem_univ _))).trans h⟩

end
end Heal.Split.Sample

/-! ## BridgeF -/

namespace Heal.Split.Sample
open Finset Select
open scoped Classical
noncomputable section

variable {r q : ℕ} [hr : Fact r.Prime] [NeZero q]
    {s : Params r} {S : Finset (ZMod r)} {C : ℝ}

def cost (s : Params r) (S : Finset (ZMod r)) (t : Code r) (f : Form q) :=
  total s t S f (Project.boxSide r (width r) s.F) (width r) (s.L/2)

def credit (s : Params r) (C : ℝ) := C * Project.pop r (width r) s.F

lemma supported {α β : Type} [Fintype α] {F : α → β} {y : β}
    (h : y ∈ support F) : ∃ a, F a = y := by
  obtain ⟨a,_,v⟩ := mem_image.mp h
  exact ⟨a,v⟩

theorem to_moments (u : Uniform s (width r)) (a : Alphabet S) (e : 160000 ≤ r)
    (v : r^34 ≤ q) (b : q ≤ 2*r^34) (d : r-1 ≤ 90*S.card) (t : Code r) (f : Form q)
    (w : cost s S t f ≤ credit s C) : HasMoments r (1/debit) C := by
  letI : NeZero (width r) := ⟨u.pos.ne'⟩
  letI : Nonempty (Col (ZMod q)) := ⟨⟨0,0,0⟩⟩
  let N := Project.boxSide r (width r) s.F
  let F := result s t S f N (width r)
  refine ⟨s,u,support F,mass F,fun Y _ => mass_nn _ _,mass_one _,?_,?_,?_⟩
  · intro Y h y l
    obtain ⟨z,rfl⟩ := supported h
    exact eligible_iff.mp (mem_filter.mp l).1
  · rw [push]
    exact first_moment u a e v b d t f
  rw [push]
  exact (triple_total s t S f N _ a (s.L/2)).trans_le w

def Within (r : ℕ) [Fact r.Prime] (C : ℝ) :=
  ∃ (s : Params r) (S : Finset (ZMod r)) (t : Code r) (q : ℕ) (z : NeZero q) (f : Form q),
    Uniform s (width r) ∧ Alphabet S ∧ r-1 ≤ 90*S.card ∧ r^34 ≤ q ∧ q ≤ 2*r^34 ∧
    @cost r q _ z s S t f ≤ credit s C

def FiniteBudget := ∃ C : ℝ, 0<C ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ h : Fact r.Prime,
  r%3 = 1 → @Within r h C

theorem supply (h : FiniteBudget) : MomentSupply := by
  obtain ⟨C,p,r₀,l⟩ := h
  have d := debit_pos
  refine ⟨1/debit,C,by positivity,p,max 160000 r₀,?_⟩
  intro r e b c
  letI : Fact r.Prime := ⟨b⟩
  obtain ⟨i,j⟩ := max_le_iff.mp e
  obtain ⟨s,S,t,q,z,f,u,a,k,m,n,w⟩ := l r j inferInstance c
  exact to_moments u a i m n k t f w

theorem from_budget (primes : PrimeSupply) (h : FiniteBudget) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Config n (K * target n) :=
  from_moments primes (supply h)

end
end Heal.Split.Sample

/-! ## Residue -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section

def chi (n : ℕ) : ℝ := if n%3=1 then 1 else if n%3=2 then -1 else 0
def level (n : ℕ) : ℝ := if n%3=1 then 1 else 0
def hsum (n : ℕ) := ∑ i ∈ Icc 1 n, chi i / i

lemma chi_mul (n m : ℕ) : chi (n*m) = chi n * chi m := by
  have e (x : ℕ) : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  unfold chi
  rw [Nat.mul_mod]
  rcases e n with a|a|a <;> rcases e m with b|b|b <;> norm_num [a,b]

lemma chi_abs (n : ℕ) : |chi n| ≤ 1 := by unfold chi;split_ifs <;> norm_num
lemma level_bounds (n : ℕ) : 0 ≤ level n ∧ level n ≤ 1 := by
  unfold level;split <;> norm_num

lemma step (n : ℕ) : level (n+1) = level n + chi (n+1) := by
  unfold level chi
  split_ifs <;> norm_num <;> omega

def endpoint (v : ℝ) (n : ℕ) := hsum n + (v-level n)/(n+1:ℝ)

lemma endpoint_step (v : ℝ) (n : ℕ) : endpoint v (n+1) =
    endpoint v n + (level (n+1)-v) / (((n:ℝ)+1)*(n+2)) := by
  unfold endpoint hsum
  rw [sum_Icc_succ_top (by omega),step]
  push_cast
  rw [show (n:ℝ)+1+1=n+2 by ring]
  field_simp
  ring

lemma monotone_left : Monotone (endpoint 0) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [endpoint_step]
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (level_bounds _).1) (by positivity))

lemma antitone_right : Antitone (endpoint 1) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [endpoint_step]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (level_bounds _).2) (by positivity))

lemma enclosed (n : ℕ) : endpoint 0 n ≤ hsum n ∧ hsum n ≤ endpoint 1 n :=
  ⟨add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (level_bounds _).1) (by positivity)),
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (level_bounds _).2) (by positivity))⟩

lemma harmonic_bounds {n : ℕ} (e : 1 ≤ n) : 1/2 ≤ hsum n ∧ hsum n ≤ 1 := by
  refine ⟨le_trans ?_ ((monotone_left e).trans (enclosed n).1),
    ((enclosed n).2.trans (antitone_right e)).trans ?_⟩ <;> norm_num [endpoint,hsum,level,chi]

lemma harmonic_gap {k n : ℕ} (h : k ≤ n) :
    |hsum k - hsum n| ≤ 1/((k:ℝ)+1) := by
  have b : endpoint 1 k - endpoint 0 k = 1/((k:ℝ)+1) := by
    unfold endpoint
    ring
  obtain ⟨x,y⟩ := enclosed k
  have u := (monotone_left h).trans (enclosed n).1
  have v := (enclosed n).2.trans (antitone_right h)
  rw [← b,abs_le]
  constructor <;> linarith

end
end Heal.Split.Progression

/-! ## LogJump -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


def f (n : ℕ) := Real.log n / n
def delta (n : ℕ) := 1/(n:ℝ) - 1/((n:ℝ)+1)
def theta (n : ℕ) := ∑ i ∈ Icc 1 n, Real.log i
def twist (n : ℕ) := ∑ i ∈ Icc 1 n, chi i / i * Real.log i

variable {n : ℕ}

lemma log_jump (e : 1 ≤ n) :
    Real.log (n+1:ℝ) - Real.log n ≤ 1/(n:ℝ) := by
  have g : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [← Real.log_div (by positivity) g.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp

lemma delta_eq (e : 1 ≤ n) : delta n = 1/((n:ℝ)*((n:ℝ)+1)) := by
  have g : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  unfold delta
  field_simp

lemma f_nn (e : 1 ≤ n) : 0 ≤ f n := div_nonneg
  (Real.log_nonneg (by exact_mod_cast e)) (by positivity)

lemma f_next (e : 1 ≤ n) :
    f (n+1) - f n + (Real.log n)*delta n ≤ delta n := by
  rw [delta_eq e]
  rw [← div_div]
  apply le_trans _ (div_le_div_of_nonneg_right (log_jump e) (by positivity : 0 ≤ (n:ℝ)+1))
  unfold f
  push_cast
  have g : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  apply le_of_eq
  field_simp
  ring

lemma f_gap (e : 1 ≤ n) : |f n - f (n+1)| ≤ f n - f (n+1) + 2*delta n := by
  have d : 0 ≤ delta n := by rw [delta_eq e];positivity
  have g := mul_nonneg (Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast e)) d
  rw [abs_le]
  constructor <;> linarith [f_next e]

lemma f_tail (e : 1 ≤ n) :
    (Real.log (n+1:ℝ))*delta n ≤ f n - f (n+1) + 2*delta n := by
  have d : 0 ≤ delta n := by rw [delta_eq e];positivity
  have l : Real.log (n+1:ℝ) - Real.log n ≤ 1 :=
    (log_jump e).trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by exact_mod_cast e : (1:ℝ) ≤ n) |>.trans
      (by norm_num))
  linarith [mul_le_mul_of_nonneg_right l d,f_next e]

lemma theta_range (e : 1 ≤ n) :
    n*(Real.log n - 1) ≤ theta n ∧ theta n ≤ n*Real.log n := by
  induction n, e using Nat.le_induction with
  | base => norm_num [theta]
  | succ n e ih =>
    unfold theta at *
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have g : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have l := (le_div_iff₀ g).mp (log_jump e)
    have u := mul_le_mul_of_nonneg_left (Real.log_le_log g (le_add_of_nonneg_right
      (by norm_num : (0:ℝ)≤1))) g.le
    constructor <;> linarith

end
end Heal.Split.Progression

/-! ## Twist -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


lemma twist_bound {n : ℕ} (e : 1 ≤ n) :
    |twist n - level n*f n| + f n ≤ 2*(1-1/(n:ℝ)) := by
  induction n, e using Nat.le_induction with
  | base => norm_num [twist,f]
  | succ n e ih =>
    have v : twist (n+1) - level (n+1)*f (n+1) =
        twist n - level n*f n + level n*(f n-f (n+1)) := by
      unfold twist f
      rw [sum_Icc_succ_top (by omega),step]
      ring
    have k : |level n * (f n - f (n+1))| ≤ f n - f (n+1) + 2*delta n := by
      rw [abs_mul,abs_of_nonneg (level_bounds n).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (level_bounds n).2).trans (f_gap e)
    rw [v]
    have y := abs_add_le (twist n - level n*f n) (level n*(f n-f (n+1)))
    rw [Nat.cast_add,Nat.cast_one]
    unfold delta at k
    linarith

lemma twist_total {n : ℕ} (e : 1 ≤ n) : |twist n| ≤ 2 := by
  have l : |level n*f n| ≤ f n := by
    rw [abs_mul,abs_of_nonneg (level_bounds n).1,abs_of_nonneg (f_nn e)]
    exact mul_le_of_le_one_left (f_nn e) (level_bounds n).2
  have t := abs_add_le (twist n - level n*f n) (level n*f n)
  rw [sub_add_cancel] at t
  linarith [twist_bound e, show 0 ≤ 1/(n:ℝ) by positivity]

end
end Heal.Split.Progression

/-! ## PrimeWeight -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


def primes (n : ℕ) := (range (n+1)).filter Nat.Prime
lemma mem_primes {p n : ℕ} : p ∈ primes n ↔ p.Prime ∧ p ≤ n := by
  simp only [primes,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]

lemma cheb (n : ℕ) : (∑ p ∈ primes n, Real.log p) ≤ 3*n := by
  have a (p : ℕ) (w : p ∈ primes n) : (0:ℝ) < p := by exact_mod_cast (mem_primes.mp w).1.pos
  rw [← Real.log_prod _ _ (fun i h => (a i h).ne')]
  have g : (∏ p ∈ primes n, (p:ℝ)) ≤ 4^n := by
    rw [← Nat.cast_prod]
    exact_mod_cast primorial_le_4_pow n
  apply (Real.log_le_log (prod_pos a) g).trans
  rw [Real.log_pow,mul_comm]
  have t : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  exact mul_le_mul_of_nonneg_right t (by positivity)

def tail (p : ℕ) := Real.log p * (1/((p:ℝ)*((p:ℝ)-1)))
lemma tail_nn {p : ℕ} (a : 2 ≤ p) : 0 ≤ tail p := by
  have h : (2:ℝ)≤p := by exact_mod_cast a
  have t : 0 < (p:ℝ)-1 := by linarith
  exact mul_nonneg (Real.log_nonneg (by linarith)) (by positivity)

lemma tail_step {n : ℕ} (e : 1 ≤ n) : tail (n+1) ≤ f n - f (n+1) + 2*delta n := by
  apply le_trans _ (f_tail e)
  unfold tail
  rw [delta_eq e]
  push_cast
  rw [add_sub_cancel_right,mul_comm ((n:ℝ)+1)]

lemma total_tail {n : ℕ} (e : 1 ≤ n) : (∑ p ∈ primes n, tail p) ≤ 2 := by
  have v : primes n ⊆ Icc 2 n := fun p g =>
    mem_Icc.mpr ⟨(mem_primes.mp g).1.two_le,(mem_primes.mp g).2⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg v (fun p h _ => tail_nn (mem_Icc.mp h).1))
  suffices (∑ i ∈ Icc 2 n, tail i) ≤ 2*(1-1/(n:ℝ)) - f n by
    linarith [f_nn e,show (0:ℝ)≤1/(n:ℝ) by positivity]
  clear v
  induction n, e using Nat.le_induction with
  | base => norm_num [f]
  | succ n e ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_one]
    have j := tail_step e
    unfold delta at j
    linarith

end
end Heal.Split.Progression

/-! ## ValuationF -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


lemma factorization_bound {p n : ℕ} (h : p.Prime) (e : 1 ≤ n) :
    n.factorization p ≤ n := by
  have d : p ^ (n.factorization p) ∣ n :=
    (h.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  exact (Nat.lt_pow_self h.one_lt).le.trans (Nat.le_of_dvd e d)

lemma log_factor {i n : ℕ} (e : 1 ≤ i) (t : i ≤ n) :
    Real.log i = ∑ p ∈ primes n, Real.log p * i.factorization p := by
  have z : i ≠ 0 := by omega
  have v : i.primeFactors ⊆ primes n := by
    intro p a
    obtain ⟨b,c,_⟩ := Nat.mem_primeFactors.mp a
    exact mem_primes.mpr ⟨b,(Nat.le_of_dvd e c).trans t⟩
  have b : (∏ p ∈ i.primeFactors, (p:ℝ) ^ i.factorization p) = i := by
    simp only [← Nat.cast_pow,← Nat.cast_prod]
    exact congrArg Nat.cast (Nat.factorization_prod_pow_eq_self z)
  rw [← sum_subset v]
  · conv => lhs;rw [← b]
    rw [Real.log_prod]
    · apply sum_congr rfl
      intro p a
      rw [Real.log_pow,mul_comm]
    intro p a
    exact pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp a).1.ne_zero)
  intro p a l
  have u : ¬p ∣ i := fun w => l (Nat.mem_primeFactors.mpr ⟨(mem_primes.mp a).1,w,z⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd u,Nat.cast_zero,mul_zero]

def pieces (n p i : ℕ) (w : ℕ → ℝ) :=
  ∑ k ∈ Icc 1 n, if p^k ∣ i then w i else 0

lemma pieces_eq {p i n : ℕ} (a : p.Prime) (b : 1 ≤ i) (c : i ≤ n) (w : ℕ → ℝ) :
    pieces n p i w = i.factorization p * w i := by
  unfold pieces
  rw [← sum_filter]
  have u := (factorization_bound a b).trans c
  have g : (Icc 1 n).filter (fun k => p^k ∣ i) = Icc 1 (i.factorization p) := by
    ext k
    simp only [mem_filter,mem_Icc,a.pow_dvd_iff_le_factorization (by omega : i ≠ 0)]
    omega
  rw [g,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]

end
end Heal.Split.Progression

/-! ## LogFactors -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


def block (n d : ℕ) (w : ℕ → ℝ) := ∑ i ∈ Icc 1 n, if d ∣ i then w i else 0

lemma block_eq (n : ℕ) {d : ℕ} (v : 0 < d) (w : ℕ → ℝ) :
    block n d w = ∑ i ∈ Icc 1 (n/d), w (i*d) := by
  unfold block
  rw [← sum_filter]
  symm
  apply sum_bij' (fun i _ => i*d) (fun i _ => i/d)
  · intro i h
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos a v,(Nat.le_div_iff_mul_le v).mp b⟩,dvd_mul_left ..⟩
  · intro i h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨e,t⟩ := mem_Icc.mp a
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le v).mpr (by rw [one_mul];exact Nat.le_of_dvd e b),
      Nat.div_le_div_right t⟩
  · exact fun _ _ => Nat.mul_div_cancel _ v
  · exact fun _ h => Nat.div_mul_cancel (mem_filter.mp h).2
  · exact fun _ _ => rfl

theorem decompose (n : ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ Icc 1 n, w i * Real.log i) =
      ∑ p ∈ primes n, Real.log p * (∑ k ∈ Icc 1 n, block n (p^k) w) := by
  have e (i : ℕ) (h : i ∈ Icc 1 n) :
      w i * Real.log i = ∑ p ∈ primes n, Real.log p * pieces n p i w := by
    obtain ⟨a,b⟩ := mem_Icc.mp h
    rw [log_factor a b,mul_sum]
    apply sum_congr rfl
    intro p l
    rw [pieces_eq (mem_primes.mp l).1 a b w]
    ring
  rw [sum_congr rfl e,sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum]
  unfold pieces block
  rw [sum_comm]

end
end Heal.Split.Progression

/-! ## BlocksF -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


def plain (n : ℕ) (_ : ℕ) := 1/(n:ℝ)
def marked (i : ℕ) := chi i / i
def model (n p : ℕ) := marked p * hsum n

variable {n d : ℕ}

lemma plain_eq (v : 0<d) (n : ℕ) : block n d (plain n) = ((n/d:ℕ):ℝ)/n := by
  rw [block_eq n v]
  simp only [plain,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  ring

lemma plain_le (v : 0<d) (e : 1 ≤ n) : |block n d (plain n)| ≤ 1/(d:ℝ) := by
  have u : 0 < n := e
  rw [plain_eq v,abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.div_mul_le_self n d

lemma plain_error (v : 0<d) (e : 1 ≤ n) :
    |block n d (plain n) - 1/(d:ℝ)| ≤ 1/(n:ℝ) := by
  have u : 0<n := e
  have b := le_trans (le_abs_self _) (plain_le v e)
  have t : n < (n/d+1)*d := (Nat.div_lt_iff_lt_mul v).mp (by omega)
  rw [abs_of_nonpos (sub_nonpos.mpr b),neg_sub,sub_le_iff_le_add,plain_eq v,← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,add_comm]
  exact_mod_cast t.le

lemma marked_eq (v : 0<d) (n : ℕ) : block n d marked = marked d * hsum (n/d) := by
  rw [block_eq n v,hsum,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold marked
  rw [chi_mul,Nat.cast_mul,div_mul_div_comm,mul_comm,mul_comm (d:ℝ)]

lemma marked_le (_v : 0<d) : |marked d| ≤ 1/(d:ℝ) := by
  rw [marked,abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (chi_abs d) (by positivity)

lemma marked_block (v : 0<d) (n : ℕ) : |block n d marked| ≤ 1/(d:ℝ) := by
  rw [marked_eq v,abs_mul]
  have a : |hsum (n/d)| ≤ 1 := by
    by_cases g : 1 ≤ n/d
    · obtain ⟨l,r⟩ := harmonic_bounds g
      rwa [abs_of_nonneg (by linarith : 0 ≤ hsum (n/d))]
    have j : n/d=0 := Nat.eq_zero_of_not_pos g
    simp [j,hsum]
  exact (mul_le_of_le_one_right (abs_nonneg _) a).trans (marked_le v)

lemma marked_error (v : 0<d) (e : 1 ≤ n) :
    |block n d marked - model n d| ≤ 1/(n:ℝ) := by
  have u : 0<n := e
  rw [marked_eq v,model,← mul_sub,abs_mul]
  apply (mul_le_mul (marked_le v) (harmonic_gap (Nat.div_le_self n d)) (abs_nonneg _)
    (by positivity)).trans
  rw [div_mul_div_comm,one_mul]
  have t : n < (n/d+1)*d := (Nat.div_lt_iff_lt_mul v).mp (by omega)
  rw [mul_comm]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast t.le)

end
end Heal.Split.Progression

/-! ## GeometricF -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


def remPower (p k : ℕ) := 1/((p:ℝ)^k*((p:ℝ)-1))

lemma power_step {p : ℕ} (h : 2 ≤ p) (k : ℕ) :
    remPower p (k+1) + 1/((p:ℝ)^(k+1)) = remPower p k := by
  have v : 2 ≤ (p:ℝ) := by exact_mod_cast h
  have a : 0 < (p:ℝ) - 1 := by linarith
  have b : 0 < (p:ℝ) := by linarith
  unfold remPower
  rw [pow_succ]
  field_simp
  ring

lemma one_prime {p k : ℕ} {f : ℕ → ℝ} {A E : ℝ} (e : 1 ≤ k) (h : 2 ≤ p)
    (a : |f 1 - A| ≤ E) (u : ∀ j : ℕ, |f j| ≤ 1/((p:ℝ)^j)) :
    |(∑ j ∈ Icc 1 k, f j) - A| ≤ E + 1/((p:ℝ)*((p:ℝ)-1)) := by
  suffices |(∑ j ∈ Icc 1 k, f j) - A| + remPower p k ≤ E + remPower p 1 by
    have v : (2:ℝ)≤p := by exact_mod_cast h
    have b : (0:ℝ) < (p:ℝ)-1 := by linarith
    have m : 0 ≤ remPower p k := by unfold remPower;positivity
    simp only [remPower,pow_one] at this
    exact (le_add_of_nonneg_right m).trans this
  induction k, e using Nat.le_induction with
  | base => simpa using add_le_add_left a (remPower p 1)
  | succ k e ih =>
    rw [sum_Icc_succ_top (by omega),add_sub_right_comm]
    have g := abs_add_le ((∑ j ∈ Icc 1 k, f j) - A) (f (k+1))
    linarith [u (k+1),power_step h k]

theorem approximate {n : ℕ} (e : 1 ≤ n) (w M : ℕ → ℝ)
    (a : ∀ d, 0<d → |block n d w - M d| ≤ 1/(n:ℝ))
    (u : ∀ d, 0<d → |block n d w| ≤ 1/(d:ℝ)) :
    |(∑ i ∈ Icc 1 n, w i * Real.log i) - (∑ p ∈ primes n, Real.log p * M p)| ≤ 5 := by
  rw [decompose,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b:=∑ p ∈ primes n, (Real.log p * (1/(n:ℝ)) + tail p))
  · apply sum_le_sum
    intro p g
    have h := (mem_primes.mp g).1
    have l := Real.log_nonneg (by exact_mod_cast h.one_lt.le : (1:ℝ) ≤ p)
    rw [← mul_sub,abs_mul,abs_of_nonneg l,tail,← mul_add]
    apply mul_le_mul_of_nonneg_left _ l
    apply one_prime (f:=fun j => block n (p^j) w) e h.two_le
    · simpa only [pow_one] using a p h.pos
    exact fun j => by simpa only [Nat.cast_pow] using u (p^j) (pow_pos h.pos _)
  rw [sum_add_distrib,← sum_mul]
  have b : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from e)
  have y := mul_le_mul_of_nonneg_right (cheb n) (show 0 ≤ 1/(n:ℝ) by positivity)
  rw [mul_assoc,mul_one_div (n:ℝ),div_self b.ne',mul_one] at y
  linarith [total_tail e]

end
end Heal.Split.Progression

/-! ## MertensF -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


def signSum (n : ℕ) := ∑ p ∈ primes n, f p * chi p
def pairSum (n : ℕ) := ∑ p ∈ primes n, f p * (1 + chi p)

lemma sign_sum {n : ℕ} (e : 1 ≤ n) : |signSum n| ≤ 14 := by
  have a := approximate e marked (model n) (fun _ h => marked_error h e)
    (fun _ h => marked_block h n)
  have k : (∑ p ∈ primes n, Real.log p * model n p) = signSum n * hsum n := by
    rw [signSum,sum_mul]
    apply sum_congr rfl
    intro p _
    unfold f model marked
    ring
  rw [k] at a
  change |twist n - signSum n * hsum n| ≤ 5 at a
  have x := abs_sub_le (signSum n * hsum n) (twist n) 0
  rw [sub_zero,abs_sub_comm (signSum n * hsum n) (twist n),sub_zero,abs_mul,
    abs_of_nonneg (show 0 ≤ hsum n by linarith [(harmonic_bounds e).1])] at x
  linarith [twist_total e,mul_le_mul_of_nonneg_left (harmonic_bounds e).1 (abs_nonneg (signSum n))]

lemma prime_weight {n : ℕ} (e : 1 ≤ n) :
    Real.log n - 6 ≤ ∑ p ∈ primes n, f p ∧ (∑ p ∈ primes n, f p) ≤ Real.log n + 5 := by
  have a := approximate e (plain n) (fun p => 1/(p:ℝ)) (fun _ h => plain_error h e)
    (fun _ h => plain_le h e)
  have x : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from e)
  have j : (∑ i ∈ Icc 1 n, plain n i * Real.log i) = theta n / n := by
    simp only [plain,← mul_sum,theta];ring
  rw [j] at a
  simp only [mul_one_div] at a
  change |theta n / n - ∑ p ∈ primes n, f p| ≤ 5 at a
  obtain ⟨l,u⟩ := theta_range e
  rw [mul_comm,← le_div_iff₀ x] at l
  rw [mul_comm,← div_le_iff₀ x] at u
  obtain ⟨i,j⟩ := abs_le.mp a
  constructor <;> linarith

theorem pair_estimate {n : ℕ} (e : 1 ≤ n) :
    Real.log n - 20 ≤ pairSum n ∧ pairSum n ≤ Real.log n + 19 := by
  have b : pairSum n = (∑ p ∈ primes n, f p) + signSum n := by
    simp only [pairSum,mul_add,mul_one,sum_add_distrib,signSum]
  rw [b]
  obtain ⟨l,u⟩ := prime_weight e
  obtain ⟨a,d⟩ := abs_le.mp (sign_sum e)
  constructor <;> linarith

end
end Heal.Split.Progression

/-! ## ProgressionF -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


theorem prime_gap {k n : ℕ} (a : 3 ≤ k) (l : k ≤ n)
    (t : Real.log k + 39 < Real.log n) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ k < p ∧ p ≤ n := by
  by_contra w
  have u : primes k ⊆ primes n := by
    intro p g
    exact mem_primes.mpr ((mem_primes.mp g).imp_right (fun h => h.trans l))
  have j : pairSum k = pairSum n := by
    apply sum_subset u
    intro p b g
    obtain ⟨h,f⟩ := mem_primes.mp b
    have i : k < p := lt_of_not_ge (fun q => g (mem_primes.mpr ⟨h,q⟩))
    have d : p%3 ≠ 0 := by
      intro v
      rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero v) with z|z <;> omega
    have e : p%3 ≠ 1 := fun y => w ⟨p,h,y,i,f⟩
    have m : p%3 = 2 := by omega
    norm_num [chi,m]
  linarith [(pair_estimate (show 1 ≤ k by omega)).2,(pair_estimate (show 1 ≤ n by omega)).1]

def ratio : ℝ := Real.exp 40 + 1
lemma ratio_one : 1 ≤ ratio := by unfold ratio;linarith [Real.exp_pos 40]

theorem interval {X : ℝ} (a : 3 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ X ≤ p ∧ (p:ℝ) ≤ ratio*X := by
  let k := ⌊X⌋₊
  let n := ⌈Real.exp 40 * (k:ℝ)⌉₊
  have e : 3 ≤ k := Nat.le_floor (by exact_mod_cast a)
  have b : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have c : Real.exp 40 * (k:ℝ) ≤ n := Nat.le_ceil _
  have l : k ≤ n := by
    exact_mod_cast (le_mul_of_one_le_left b.le (Real.one_le_exp (by norm_num : (0:ℝ)≤40))).trans c
  have z := Real.log_le_log (by positivity) c
  rw [Real.log_mul (Real.exp_pos _).ne' b.ne',Real.log_exp] at z
  obtain ⟨p,h,u,v,g⟩ := prime_gap e l (by linarith)
  have m : X < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have y : (k:ℝ) ≤ X := Nat.floor_le (by linarith)
  have o : (n:ℝ) < Real.exp 40 * (k:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨p,h,u,m.le.trans (by exact_mod_cast v),?_⟩
  apply (Nat.cast_le.mpr g).trans
  unfold ratio
  linarith [mul_le_mul_of_nonneg_left y (Real.exp_pos 40).le]

end
end Heal.Split.Progression

/-! ## Wider -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


open Select

theorem across {c C B : ℝ} {r n d : ℕ} (m : HasMoments r c C)
    (a : 0<c) (p : 0 < d) (k : 2*C ≤ c*d^2) (b : 1 ≤ B) (l : 2*d ≤ c*B)
    (g : 4 ≤ n) (v : (2*(100*(ratio*B)))^2 ≤ (n:ℝ)) (e : 100*B*Select.scale n ≤ (r:ℝ))
    (t : (r:ℝ) ≤ ratio*(100*B*Select.scale n)) :
    Config n (target n/(32*(Select.factor (ratio*B))^2)) := by
  have z := scale_positive (by omega : 1<n)
  let D := (r:ℝ)/(100*Select.scale n)
  have q : B ≤ D := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have j : D ≤ ratio*B := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := b.trans q
  have x : (0:ℝ) < D := by linarith
  have w : 100*D*Select.scale n = (r:ℝ) := by
    unfold D
    field_simp
    ring
  have y : (2*(100*D))^2 ≤ (n:ℝ) := by
    apply le_trans _ v
    gcongr
  have u := matched m a p k h (l.trans (mul_le_mul_of_nonneg_left q a.le)) g y w.le
    (by rw [w];linarith [Nat.cast_nonneg (α:=ℝ) r])
  apply Select.monotone u
  apply div_le_div_of_nonneg_left _ _ _
  · rw [target_eq (by omega)]
    positivity
  · have o := one_factor h
    have i := zero_lt_one.trans_le o
    positivity
  have i := zero_lt_one.trans_le (one_factor h)
  have o : Select.factor D ≤ Select.factor (ratio*B) := by unfold Select.factor;gcongr
  gcongr

theorem from_means (means : MomentSupply) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Config n (K * target n) := by
  obtain ⟨c,C,a,_,r₀,t⟩ := means
  obtain ⟨d,p,k,B,b,l⟩ := constants (C:=C) a
  let X := max 3 (r₀:ℝ)
  obtain ⟨n₀,w⟩ := exists_nat_gt (max (X^1494) ((2*(100*(ratio*B)))^2))
  have z := zero_lt_one.trans_le (one_factor (one_le_mul_of_one_le_of_one_le ratio_one b))
  refine ⟨1/(32*(Select.factor (ratio*B))^2),by positivity,max 4 n₀,?_⟩
  intro n u
  obtain ⟨g,y⟩ := max_le_iff.mp u
  have v := w.le.trans (Nat.cast_le.mpr y)
  obtain ⟨i,j⟩ := max_le_iff.mp v
  have o := scale_start g b i
  obtain ⟨r,h,e,v₁,v₂⟩ := interval ((le_max_left ..).trans o)
  have rge : r₀ ≤ r := by exact_mod_cast ((le_max_right ..).trans o).trans v₁
  rw [one_div,inv_mul_eq_div]
  exact across (t r rge h e) a p k b l g j v₁ v₂

theorem from_finite (h : Sample.FiniteBudget) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Config n (K * target n) :=
  from_means (Sample.supply h)

end
end Heal.Split.Progression

/-! ## ColorCost -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section

open Shell

lemma yes_mono {P Q : Prop} (h : P → Q) : yes P ≤ yes Q := by
  by_cases p : P
  · rw [yes_of p,yes_of (h p)]
  rw [no_of p]
  exact yes_nn _

lemma prob_nn {α : Type} [Fintype α] (P : α → Prop) : 0 ≤ avg (fun a => yes (P a)) :=
  avg_nn (fun _ => yes_nn _)

variable {m : ℕ} [NeZero m] {T : ℝ} {x y : Vector}

lemma color_bound (a : tiny x) (θ : Axis → Fin (colors m)) :
    avg (fun k => yes (accepted m T x (θ,k))) ≤ 1/(colors m:ℝ) := by
  rw [count_color a]
  exact div_le_div_of_nonneg_right (sub_le_self _ (yes_nn _)) (by positivity)

lemma solo_upper (a : tiny x) :
    avg (fun g => yes (accepted m T x g)) ≤ 1/(colors m:ℝ) := by
  rw [avg_prod]
  exact avg_le_const (fun _ => color_bound a _)

def price (m : ℕ) (D : ℝ) := 2*widthCell m/D + 1/(colors m:ℝ)

lemma two_upper (a : tiny x) {D : ℝ} (b : 0<D) (k : Axis) (d : D ≤ |x k - y k|) :
    avg (fun g => yes (accepted m T x g ∧ accepted m T y g)) ≤
      price m D * (1/(colors m:ℝ)) := by
  have c : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let F (θ : Axis → Fin (colors m)) :=
    |energy (slope θ) x-energy (slope θ) y| ≤ widthCell m
  have t : avg (fun θ => yes (F θ)) ≤ price m D :=
    direction x y k (by unfold widthCell;positivity) b d
  rw [avg_prod]
  apply le_trans _ (mul_le_mul_of_nonneg_right t (by positivity))
  rw [← avg_right]
  apply avg_mono
  intro θ
  have u (j : Fin (colors m)) :
      yes (accepted m T x (θ,j) ∧ accepted m T y (θ,j)) ≤
        yes (F θ) * yes (accepted m T x (θ,j)) := by
    rw [← yes_and]
    exact yes_mono (fun h => ⟨(cell c h.1 h.2).le,h.1⟩)
  apply (avg_mono u).trans
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_left (color_bound a _) (yes_nn _)

omit [NeZero m] in
lemma price_nn {D : ℝ} (b : 0<D) : 0 ≤ price m D := by
  unfold price widthCell
  positivity

lemma price_digit :
    price m (1/(m:ℝ)) * colors m ≤ 401*(m:ℝ) := by
  have h := Nat.pos_of_ne_zero (NeZero.ne m)
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast h
  have b : 0 < (m:ℝ) := by linarith
  calc
    _ = 400*(m:ℝ)+1 := by
      unfold price widthCell colors
      push_cast
      field_simp
      ring
    _ ≤ _ := by linarith

end
end Heal.Split.Sample

/-! ## MeetF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section


variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]

def meet (j : Row α) (a : Row (β → Prop)) (z : α → β) := ∀ i, a i (z (j i))

lemma meet_one (j : Row α) (a : Row (β → Prop)) (i : Fin 3) :
    avg (fun z => yes (meet j a z)) ≤ avg (fun g => yes (a i g)) := by
  exact (avg_mono (fun z => yes_mono (fun h : meet j a z => h i))).trans_eq
    (avg_one (j i) (fun g => yes (a i g)))

lemma meet_same (j : Row α) (a : Row (β → Prop)) {i l : Fin 3} (s : j i = j l) :
    avg (fun z => yes (meet j a z)) ≤ avg (fun g => yes (a i g ∧ a l g)) := by
  apply le_trans _ (avg_one (j i) (fun g => yes (a i g ∧ a l g))).le
  exact avg_mono fun z => yes_mono (fun h => ⟨h i,by rw [s];exact h l⟩)

lemma prob_two {i l : α} (s : i ≠ l) (f g : β → Prop) :
    avg (fun z : α → β => yes (f (z i) ∧ g (z l))) =
      avg (fun v => yes (f v)) * avg (fun v => yes (g v)) := by
  simp only [yes_and]
  rw [independent i (fun v => yes (f v)) (fun z => yes (g (z l))) (by
    intro z v;simp only [Function.update_of_ne (Ne.symm s)]),avg_one l (fun v => yes (g v))]

lemma meet_two (j : Row α) (a : Row (β → Prop)) {i l : Fin 3} (s : j i ≠ j l) :
    avg (fun z => yes (meet j a z)) ≤
    avg (fun g => yes (a i g)) * avg (fun g => yes (a l g)) := by
  rw [← prob_two s]
  exact avg_mono fun z => yes_mono (fun h => ⟨h i,h l⟩)

lemma meet_both (j : Row α) (a : Row (β → Prop)) {i l k : Fin 3}
    (s : j i = j l) (t : j i ≠ j k) :
    avg (fun z => yes (meet j a z)) ≤
    avg (fun g => yes (a i g ∧ a l g)) * avg (fun g => yes (a k g)) := by
  rw [← prob_two t]
  exact avg_mono fun z => yes_mono (fun h => ⟨⟨h i,by rw [s];exact h l⟩,h k⟩)

lemma meet_all (j : Row α) (a : Row (β → Prop)) (s : Function.Injective j) :
    avg (fun z => yes (meet j a z)) ≤ avg (fun g => yes (a 0 g)) *
      (avg (fun g => yes (a 1 g)) * avg (fun g => yes (a 2 g))) := by
  rw [← prob_two (s.ne (by decide : (1:Fin 3)≠2))]
  let F := fun z : α → β => yes (a 1 (z (j 1)) ∧ a 2 (z (j 2)))
  have l (z : α → β) (v : β) : F (Function.update z (j 0) v) = F z := by
    unfold F
    rw [Function.update_of_ne (s.ne (by decide : (1:Fin 3)≠0)),
      Function.update_of_ne (s.ne (by decide : (2:Fin 3)≠0))]
  rw [← independent (j 0) (fun v => yes (a 0 v)) F l]
  apply avg_mono
  intro z
  unfold F
  rw [← yes_and]
  exact yes_mono (fun h => ⟨h 0,h 1,h 2⟩)

end
end Heal.Split.Sample

/-! ## LastCost -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section

open Shell
variable {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} [NeZero m]
    (j : Row α) (T : ℝ) {w : Row Vector}

def lastRate (m : ℕ) (j : Row α) (T : ℝ) (w : Row Vector) :=
  avg (fun z => yes (meet j (fun i => accepted m T (w i)) z))

def U (m : ℕ) (j : Row α) (T : ℝ) (w : Row Vector) :=
  (colors m:ℝ)^3 * lastRate m j T w

lemma normalize_U {k : ℕ} (h : 0<k) {v c : ℝ} (b : v ≤ c * (1/(k:ℝ))^3) :
    (k:ℝ)^3*v ≤ c := by
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm v] at b
  exact b

theorem distinct_last (l : Function.Injective j) (a : ∀ i, tiny (w i)) :
    lastRate m j T w ≤ (1/(colors m:ℝ))^3 := by
  apply (meet_all j (fun i => accepted m T (w i)) l).trans
  rw [show ∀ x : ℝ, x^3=x*(x*x) by intro x;ring]
  exact mul_le_mul (solo_upper (a 0))
    (mul_le_mul (solo_upper (a 1)) (solo_upper (a 2)) (prob_nn _) (by positivity))
    (mul_nonneg (prob_nn _) (prob_nn _)) (by positivity)

theorem equation14 (a : ∀ i, tiny (w i)) :
    (Function.Injective j → U m j T w ≤ 1) ∧
    (∀ i l, j i ≠ j l → U m j T w ≤ colors m) ∧ U m j T w ≤ (colors m:ℝ)^2 := by
  have p := colors_pos (Nat.pos_of_ne_zero (NeZero.ne m))
  refine ⟨fun h => normalize_U p (by rw [one_mul];exact distinct_last j T h a),?_,?_⟩
  · intro i l h
    apply normalize_U p
    apply (meet_two j (fun i => accepted m T (w i)) h).trans
    apply (mul_le_mul (solo_upper (a i)) (solo_upper (a l)) (prob_nn _) (by positivity)).trans
    exact le_of_eq (by field_simp;ring)
  apply normalize_U p
  apply (meet_one j (fun i => accepted m T (w i)) 0).trans
  apply (solo_upper (a 0)).trans
  exact le_of_eq (by field_simp;ring)

theorem price_last (a : ∀ i, tiny (w i)) {i l : Fin 3} (s : j i = j l)
    {D : ℝ} (p : 0<D) (k : Axis) (d : D ≤ |w i k - w l k|) :
    U m j T w ≤ price m D * (colors m:ℝ)^2 ∧
      ∀ b, j i ≠ j b → U m j T w ≤ price m D * colors m := by
  have t := colors_pos (Nat.pos_of_ne_zero (NeZero.ne m))
  have g := two_upper (T:=T) (m:=m) (a i) p k d
  constructor
  · apply normalize_U t
    apply (meet_same j (fun i => accepted m T (w i)) s).trans
    exact g.trans_eq (by field_simp;ring)
  intro b h
  apply normalize_U t
  apply (meet_both j (fun i => accepted m T (w i)) s h).trans
  have z := price_nn (m:=m) p
  exact (mul_le_mul g (solo_upper (a b)) (prob_nn _) (by positivity)).trans_eq (by field_simp;ring)

end
end Heal.Split.Sample

/-! ## DigitCost -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section

open Shell Count

variable {r m q N : ℕ} [hr : Fact r.Prime] {s : Params r} (S : Finset (ZMod r))
   {Y : Mat} (x : Row (s.Key S))

lemma axis_gap {d e : DigitIndex → ℤ} (n : d ≠ e) (_p : 0<m) (y z : Row ℤ) :
    ∃ k : Axis, 1/(m:ℝ) ≤ |pack m N d y k - pack m N e z k| := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp n
  refine ⟨.inl i,?_⟩
  change 1/(m:ℝ) ≤ |(d i:ℝ)/m - (e i:ℝ)/m|
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,one_pow]
  exact diff_square h

def keys (q : ℕ) (Y : Mat) : Row (Tag r q) := fun i => tag s S q (Y i) (x i)
def tests (m N : ℕ) (Y : Mat) : Row Vector := fun i => testVec s m N (x i).2 (Y i)

variable [NeZero q] [NeZero m]

def risk (m N q : ℕ) [NeZero q] (Y : Mat) :=
  U m (keys S x q Y) (spacing N s.h q) (tests S x m N Y)

theorem digit_saving (u : Uniform s m) (h : ∀ i, Project.Box N (Y i))
    {i l : Fin 3} (v : keys S x q Y i = keys S x q Y l) (a : (x i).2 ≠ (x l).2) :
    risk S x m N q Y ≤ 401*m*colors m ∧
    ∀ b, keys S x q Y i ≠ keys S x q Y b → risk S x m N q Y ≤ 401*m := by
  have c : ∀ i, tiny (tests S x m N Y i) := fun i => small_vec u (h i) _
  obtain ⟨k,t⟩ := axis_gap (m:=m) (N:=N) ((digits_injective s).ne a) u.pos (vec (Y i)) (vec (Y l))
  have f := u.pos
  have e : 0 < 1/(m:ℝ) := by positivity
  obtain ⟨j,z⟩ := price_last _ (spacing N s.h q) (m:=m) c v e k t
  refine ⟨j.trans ?_,fun b g => (z b g).trans price_digit⟩
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right price_digit (by positivity)

end
end Heal.Split.Sample

/-! ## AffineF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section


variable {K : Type} [CommRing K]

def gap (x y : Col K) : Col K := ⟨x.a-y.a,x.u-y.u,x.v-y.v⟩
lemma gap_zero {x y : Col K} : gap x y = ⟨0,0,0⟩ ↔ x=y := by
  simp only [gap,Col.mk.injEq,sub_eq_zero]
  exact ⟨fun a => col_ext a.1 a.2.1 a.2.2, fun e => by rw [e];simp⟩

lemma transport (G : Chart K) (x y : Col K) :
    gap (transform G x) (transform G y) = mult G.1.val (gap x y) := by
  apply col_ext <;> simp only [gap,transform,shift,mult] <;> ring

lemma transform_inj (G : Chart K) : Function.Injective (transform G) := by
  intro x y t
  apply mul_inj G.1
  simp only [transform,shift,Col.mk.injEq,add_right_inj] at t
  exact col_ext t.1 t.2.1 t.2.2

lemma preimage {G : SL K} {t x y : Col K} :
    transform (G,t) x = y ↔ t = gap y (mult G.val x) := by
  cases t
  cases y
  simp only [transform,shift,gap,Col.mk.injEq,eq_sub_iff_add_eq]

lemma transport_scale (G : Chart K) {x y z : Col K} {b : K}
    (h : gap z x = scaleCol b (gap y x)) :
    gap (transform G z) (transform G x) = scaleCol b (gap (transform G y) (transform G x)) := by
  rw [transport,transport,h]
  apply col_ext <;> simp only [scaleCol,mult] <;> ring

end
end Heal.Split.Sample

/-! ## NormF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section


variable {K : Type} [Field K]
def normForm (ν x y : K) := x^2 - ν*y^2

lemma nonsquare [Fintype K] (g : (2:K) ≠ 0) : ∃ ν : K, ∀ x : K, x^2 ≠ ν := by
  by_contra! h
  have t : Function.Injective (fun x : K => x^2) := Finite.injective_iff_surjective.mpr h
  have u : (1:K) = -1 := t (by simp)
  exact g (by linear_combination u)

lemma norm_zero {ν x y : K} (h : ∀ z : K, z^2 ≠ ν) (e : normForm ν x y = 0) :
    x = 0 ∧ y = 0 := by
  by_cases u : y = 0
  · simp [normForm,u] at e
    exact ⟨e,u⟩
  apply False.elim
  apply h (x/y)
  rw [div_pow,div_eq_iff (pow_ne_zero _ u)]
  exact sub_eq_zero.mp e

lemma norm_line {ν : K} {x y z : Col K} (b : K)
    (a : x.v = normForm ν x.a x.u) (c : y.v = normForm ν y.a y.u)
    (d : z.v = normForm ν z.a z.u) (t : gap z x = scaleCol b (gap y x)) :
    b*(b-1)*normForm ν (y.a-x.a) (y.u-x.u) = 0 := by
  simp only [gap,scaleCol,Col.mk.injEq,sub_eq_iff_eq_add] at t
  obtain ⟨l,m,w⟩ := t
  rw [d,a,c,l,m] at w
  unfold normForm at *
  linear_combination w

lemma graph_cap {ν : K} (h : ∀ z : K, z^2 ≠ ν) {x y z : Col K}
    (u : y ≠ x) (v : z ≠ x) (w : z ≠ y) (b : K)
    (a : x.v = normForm ν x.a x.u) (c : y.v = normForm ν y.a y.u)
    (d : z.v = normForm ν z.a z.u) (t : gap z x = scaleCol b (gap y x)) : False := by
  rcases mul_eq_zero.mp (norm_line b a c d t) with e|e
  · rcases mul_eq_zero.mp e with f|f
    · apply v
      apply gap_zero.mp
      rw [t,f]
      simp [scaleCol]
    apply w
    rw [sub_eq_zero.mp f] at t
    simp only [gap,scaleCol,Col.mk.injEq,one_mul,sub_left_inj] at t
    exact col_ext t.1 t.2.1 t.2.2
  obtain ⟨l,m⟩ := norm_zero h e
  rw [sub_eq_zero.mp l,sub_eq_zero.mp m] at c
  exact u (col_ext (sub_eq_zero.mp l) (sub_eq_zero.mp m) (c.trans a.symm))

lemma graph_free {ν : K} (h : ∀ z : K, z^2 ≠ ν) {x y z : Col K} (G : Chart K)
    (u : y ≠ x) (v : z ≠ x) (w : z ≠ y)
    (a : chartTest (normForm ν) G x) (c : chartTest (normForm ν) G y)
    (d : chartTest (normForm ν) G z) : ¬parallel (gap y x) (gap z x) := by
  intro t
  obtain ⟨b,j⟩ := Count.proportional (mt gap_zero.mp u) t
  exact graph_cap h ((transform_inj G).ne u) ((transform_inj G).ne v) ((transform_inj G).ne w)
    b a c d (transport_scale G j)

end
end Heal.Split.Sample

/-! ## HitF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section


variable {K : Type} [CommRing K] [Fintype K]

def edges (X : Frame K) : Frame K :=
  ![gap (X 1) (X 0),gap (X 2) (X 0),⟨0,0,0⟩]
def hit (X Y : Frame K) (G : Chart K) := ∀ i, transform G (X i) = Y i

omit [Fintype K] in
lemma hit_forces {X Y : Frame K} {G : Chart K} (e : hit X Y G) :
    act G.1.val (edges X) = edges Y ∧ G.2 = gap (Y 0) (mult G.1.val (X 0)) := by
  refine ⟨?_,preimage.mp (e 0)⟩
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · exact (transport G (X 1) (X 0)).symm.trans (by rw [e 1,e 0];rfl)
  · exact (transport G (X 2) (X 0)).symm.trans (by rw [e 2,e 0];rfl)
  simp [act,edges,mult]

lemma orbit_prob (X Y : Frame K) :
    avg (fun G : SL K => yes (act G.val X = Y)) ≤ 1/((Action.orbit X).card:ℝ) := by
  apply le_trans (b:=if Y ∈ Action.orbit X then (1:ℝ)/(Action.orbit X).card else 0)
  · rw [← on_mean,avg]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro G _
    by_cases e : act G.val X = Y <;> simp [yes,e]
  split
  · exact le_rfl
  positivity

lemma hit_bound (X Y : Frame K) :
    avg (fun G => yes (hit X Y G)) ≤
      1/((Action.orbit (edges X)).card:ℝ) * (1/(Fintype.card K:ℝ)^3) := by
  have b : Fintype.card (Col K) = Fintype.card K ^3 := by
    rw [Fintype.card_congr (asTriple (K:=K)),Fintype.card_prod,Fintype.card_prod];ring
  rw [avg_prod]
  apply le_trans _ (mul_le_mul_of_nonneg_right (orbit_prob (edges X) (edges Y)) (by positivity))
  rw [← avg_right]
  apply avg_mono
  intro G
  apply le_trans (avg_mono fun t => yes_mono (fun h : hit X Y (G,t) => hit_forces h))
  simp only [yes_and,avg_mul,avg_eq,b,Nat.cast_pow,le_refl]

end
end Heal.Split.Sample

/-! ## CoverF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section


variable {K : Type} [CommRing K] [Fintype K]

lemma cover_bound {I : Type} [Fintype I] (X : Frame K) (Y : I → Frame K)
    (P : Chart K → Prop) (h : ∀ G, P G → ∃ i, hit X (Y i) G) :
    avg (fun G => yes (P G)) ≤ (Fintype.card I:ℝ) *
      (1/((Action.orbit (edges X)).card:ℝ) * (1/(Fintype.card K:ℝ)^3)) := by
  have u (G : Chart K) : yes (P G) ≤ ∑ i, yes (hit X (Y i) G) := by
    by_cases p : P G
    · obtain ⟨i,t⟩ := h G p
      apply le_trans (b:=yes (hit X (Y i) G))
      · rw [yes_of p,yes_of t]
      exact single_le_sum (f:=fun i => yes (hit X (Y i) G)) (fun _ _ => yes_nn _) (mem_univ i)
    rw [no_of p]
    exact sum_nonneg (fun _ _ => yes_nn _)
  apply (avg_mono u).trans
  rw [avg_sum]
  have v := sum_le_sum (s:=univ) (fun i _ => hit_bound X (Y i))
  simpa only [sum_const,card_univ,nsmul_eq_mul] using v

def graphPoint (f : K → K → K) (p : K × K) : Col K := ⟨p.1,p.2,f p.1 p.2⟩

omit [Fintype K] in
lemma graph_exists {f : K → K → K} {G : Chart K} {x : Col K} (e : chartTest f G x) :
    ∃ p, transform G x = graphPoint f p := by
  exact ⟨((transform G x).a,(transform G x).u),col_ext rfl rfl e⟩

end
end Heal.Split.Sample

/-! ## CapF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section


variable {K : Type} [Field K] [Fintype K] (f : K → K → K)

def onGraph (f : K → K → K) (X : Frame K) (G : Chart K) :=
  ∀ i, chartTest f G (X i)

lemma cover_triple (X : Frame K) (u : ¬parallel (gap (X 1) (X 0)) (gap (X 2) (X 0))) :
    avg (fun g => yes (onGraph f X g)) ≤ 4/(Fintype.card K:ℝ)^3 := by
  let Y := fun t : Row (K × K) => graphPoint f ∘ t
  have v (G : Chart K) (h : onGraph f X G) : ∃ i, hit X (Y i) G := by
    choose p t using (fun i => graph_exists (h i))
    exact ⟨p,t⟩
  apply (cover_bound X Y _ v).trans
  have s : Fintype.card (Row (K × K)) = Fintype.card K ^6 := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
    ring
  have d : (Fintype.card K:ℝ)^6 ≤ 4*(Action.orbit (edges X)).card := by
    exact_mod_cast double_bound (edges X) 1 u
  have b : (0:ℝ) < (Action.orbit (edges X)).card := by
    have y : 0 < (Fintype.card K:ℝ)^6 := by positivity
    linarith
  rw [s,Nat.cast_pow,← mul_assoc,mul_one_div,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ b).mpr d) (by positivity)

lemma cover_pair (x y : Col K) (v : y ≠ x) :
    avg (fun g => yes (chartTest f g x ∧ chartTest f g y)) ≤ 2/(Fintype.card K:ℝ)^2 := by
  let X := ![x,y,y]
  let Y := fun t : (K × K) × (K × K) => ![graphPoint f t.1,graphPoint f t.2,graphPoint f t.2]
  have e (G : Chart K) (h : chartTest f G x ∧ chartTest f G y) : ∃ i, hit X (Y i) G := by
    obtain ⟨a,b⟩ := graph_exists h.1
    obtain ⟨c,d⟩ := graph_exists h.2
    refine ⟨(a,c),?_⟩
    intro i
    rcases cases3 i with rfl|rfl|rfl
    · exact b
    · exact d
    exact d
  apply (cover_bound X Y _ e).trans
  have s : Fintype.card ((K × K) × (K × K)) = Fintype.card K ^4 := by
    rw [Fintype.card_prod,Fintype.card_prod];ring
  have d : (Fintype.card K:ℝ)^3 ≤ 2*(Action.orbit (edges X)).card := by
    exact_mod_cast single_bound (edges X) (mt gap_zero.mp v)
  have b : (0:ℝ) < (Action.orbit (edges X)).card := by
    have y : 0 < (Fintype.card K:ℝ)^3 := by positivity
    linarith
  rw [s,Nat.cast_pow]
  apply le_trans (b:=((Fintype.card K:ℝ)^3/(Action.orbit (edges X)).card) / (Fintype.card K:ℝ)^2)
  · apply le_of_eq
    field_simp
    ring
  exact div_le_div_of_nonneg_right ((div_le_iff₀ b).mpr d) (by positivity)

lemma cover_distinct {ν : K} (h : ∀ z : K, z^2 ≠ ν) (X : Frame K) (u : Function.Injective X) :
    avg (fun g => yes (onGraph (normForm ν) X g)) ≤ 4/(Fintype.card K:ℝ)^3 := by
  by_cases e : ∃ G, onGraph (normForm ν) X G
  · obtain ⟨G,w⟩ := e
    apply cover_triple
    exact graph_free h G (u.ne (by decide : (1:Fin 3)≠0)) (u.ne (by decide : (2:Fin 3)≠0))
      (u.ne (by decide : (2:Fin 3)≠1)) (w 0) (w 1) (w 2)
  push_neg at e
  simp only [avg,no_of (e _),sum_const_zero,zero_div]
  positivity

end
end Heal.Split.Sample

/-! ## QBounds -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section

open Count

variable {q : ℕ} [hq : Fact q.Prime] {Y : Mat}

def W (f : Form q) (Y : Mat) := (q:ℝ)^3 * avg (fun G => yes (capThree f Y G))

lemma cap_different {ν : ZMod q} (v : ∀ z : ZMod q, z^2 ≠ ν)
    (d : Function.Injective (modFrame q Y)) :
    avg (fun G => yes (capThree (normForm ν) Y G)) ≤ 4/(q:ℝ)^3 := by
  have c := cover_distinct v _ d
  rw [ZMod.card] at c
  exact (avg_change _ _ _).trans_le c

lemma W_distinct {ν : ZMod q} (v : ∀ z : ZMod q, z^2 ≠ ν)
    (d : Function.Injective (modFrame q Y)) : W (normForm ν) Y ≤ 4 := by
  have e := hq.out.pos
  have u := (le_div_iff₀ (by positivity)).mp (cap_different v d)
  rwa [W,mul_comm]

lemma W_two (f : Form q) {i j : Fin 3} (a : cast q (Y i) ≠ cast q (Y j)) :
    W f Y ≤ 2*q := by
  have u := cover_pair f _ _ a
  rw [ZMod.card] at u
  have b : avg (fun G => yes (capThree f Y G)) ≤ 2/(q:ℝ)^2 := by
    have w : avg (fun G => yes (chartTest f G (cast q (Y j)) ∧ chartTest f G (cast q (Y i)))) ≤
        2/(q:ℝ)^2 := (avg_change _ _ _).trans_le u
    apply le_trans _ w
    exact avg_mono fun G => yes_mono fun h => ⟨h j,h i⟩
  have e := hq.out.pos
  unfold W
  rw [pow_succ',mul_assoc]
  have t := (le_div_iff₀ (by positivity)).mp b
  rw [mul_comm] at t
  exact (mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ)≤q)).trans_eq (mul_comm ..)

lemma W_any (f : Form q) (Y : Mat) : W f Y ≤ (q:ℝ)^2 := by
  have b : avg (fun G => yes (capThree f Y G)) ≤ 1/(q:ℝ) :=
    (avg_mono (fun G => yes_mono fun h : capThree f Y G => h 0)).trans_eq (cap_mean f _)
  have e := hq.out.pos
  unfold W
  apply (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq
  field_simp
  ring

lemma det_injective {K : Type} [CommRing K] (X : Frame K) (e : det X ≠ 0) :
    Function.Injective X := by
  intro i j a
  by_contra v
  apply e
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    first | exact (v rfl).elim | (simp only [det,alt,a];ring)

omit hq in
lemma mod_distinct (z : det Y ≠ 0) (e : (det Y).natAbs < q) :
    Function.Injective (modFrame q Y) := by
  apply det_injective
  unfold modFrame
  rw [← det_cast]
  intro h
  have g := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  have t : q ∣ (det Y).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr g
  exact (not_le.mpr e) (Nat.le_of_dvd (Int.natAbs_pos.mpr z) t)

end
end Heal.Split.Sample

/-! ## QScale -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section


def cut : ℕ := 23040^7*2^17
def start : ℕ := max 160000 ((2*cut)^2+1)

lemma log_offset {r : ℕ} (a : start ≤ r) : (cut:ℝ)*Real.log r < r := by
  have e := (max_le_iff.mp a).2
  have v : (2*(cut:ℝ))^2 < (r:ℝ) := by exact_mod_cast Nat.lt_of_succ_le e
  have g : (0:ℝ) < cut := by unfold cut;positivity
  have b : (0:ℝ) < r := by linarith [sq_nonneg (2*(cut:ℝ))]
  have t := Real.log_le_sub_one_of_pos (show 0 < (r:ℝ)/(2*(cut:ℝ)) by positivity)
  rw [Real.log_div b.ne' (by positivity),le_sub_iff_add_le] at t
  have z := (le_div_iff₀ (by positivity)).mp t
  have l := Real.log_le_sub_one_of_pos (show 0<2*(cut:ℝ) by positivity)
  linarith [mul_le_mul_of_nonneg_left l g.le]

lemma L_small {r : ℕ} {s : Params r} (u : Uniform s (width r)) (a : start ≤ r) :
    s.L < r^34 := by
  have t := s.large
  have p : 0<r := by omega
  have b := log_offset a
  have h := (width_bounds (show 30<r by omega)).2.2.2
  have g : (23040:ℝ)^7 * ((r:ℝ)*width r)^17 < (r:ℝ)^34 := by
    calc
      _ = (23040:ℝ)^7*(r:ℝ)^17*(width r:ℝ)^17 := by ring
      _ ≤ (23040:ℝ)^7*(r:ℝ)^17*(2^17*((r:ℝ)^16*Real.log r)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = (r:ℝ)^33*((cut:ℝ)*Real.log r) := by unfold cut;push_cast;ring
      _ < (r:ℝ)^33*r := mul_lt_mul_of_pos_left b (by positivity)
      _ = _ := by ring
  have j : 23040^7 * (r*width r)^17 < r^34 := by exact_mod_cast g
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le r)
  apply u.modulus.2.trans_lt
  rw [mul_comm (23040^7),mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left j p

theorem second_prime {r : ℕ} (e : start ≤ r) :
    ∃ q : ℕ, q.Prime ∧ r^34 < q ∧ q ≤ 2*r^34 ∧ 2 < q ∧
      ∀ s : Params r, Uniform s (width r) → s.L < q ∧ Nat.Coprime q s.h := by
  have v := (max_le_iff.mp e).1
  have p : 0<r := by omega
  obtain ⟨q,hq,a,b⟩ := Nat.exists_prime_lt_and_le_two_mul (r^34) (pow_pos p _).ne'
  have g := (Nat.le_self_pow (by decide : (34:ℕ)≠0) r).trans_lt a
  refine ⟨q,hq,a,b,by omega,?_⟩
  intro s u
  have l := (L_small u e).trans a
  refine ⟨l,?_⟩
  have c (n : ℕ) (h : 0<n) (k : n<q) : Nat.Coprime q n :=
    hq.coprime_iff_not_dvd.mpr (fun t => (not_le.mpr k) (Nat.le_of_dvd h t))
  exact (c r p g).mul_right (c s.L s.Lpos l)

end
end Heal.Split.Sample

/-! ## ReadyF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime]

structure Scheme (r : ℕ) [Fact r.Prime] where
  s : Params r
  S : Finset (ZMod r)
  t : Code r
  q : ℕ
  ν : ZMod q
  large : start ≤ r
  u : Uniform s (width r)
  a : Alphabet S
  d : r-1 ≤ 90*S.card
  prime : q.Prime
  odd : 2 < q
  lower : r^34 < q
  upper : q ≤ 2*r^34
  window : s.L < q
  coprime : Nat.Coprime q s.h
  nonsq : ∀ z : ZMod q, z^2 ≠ ν

theorem ready (e : start ≤ r) (g : r%3=1) : Nonempty (Scheme r) := by
  obtain ⟨s,S,u,a,d,_,⟨t⟩,_⟩ := two_label (r:=r) (max_le_iff.mp e).1 g
  obtain ⟨q,h,l,b,p,w⟩ := second_prime e
  letI : Fact q.Prime := ⟨h⟩
  have m : (2:ZMod q) ≠ 0 := by
    intro bad
    have j : (q:ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa using bad)
    have v : q ∣ 2 := by exact_mod_cast j
    exact not_le.mpr p (Nat.le_of_dvd (by decide) v)
  obtain ⟨ν,hν⟩ := nonsquare m
  exact ⟨⟨s,S,t,q,ν,e,u,a,d,h,p,l,b,(w s u).1,(w s u).2,hν⟩⟩

namespace Scheme
variable (D : Scheme r)

instance primeQ : Fact D.q.Prime := ⟨D.prime⟩

def N := Project.boxSide r (width r) D.s.F
def P := Project.pop r (width r) D.s.F
abbrev seed := Seeds D.s D.q (width r)
def points := result D.s D.t D.S (normForm D.ν) D.N (width r)
def triples := cost D.s D.S D.t (normForm D.ν)

theorem moments16 :
    1/(debit:ℝ)*D.P ≤ avg (fun z : D.seed => ((D.points z).card:ℝ)) ∧
    avg (fun z : D.seed => ((Select.bad (D.points z) (D.s.L/2)).card:ℝ)) = D.triples := by
  letI : NeZero (width r) := ⟨D.u.pos.ne'⟩
  exact ⟨first_moment D.u D.a (max_le_iff.mp D.large).1 D.lower.le D.upper D.d D.t _,
    triple_total D.s D.t D.S _ _ _ D.a _⟩

theorem within {C : ℝ} (t : D.triples ≤ C*D.P) : Within r C :=
  ⟨D.s,D.S,D.t,D.q,inferInstance,normForm D.ν,D.u,D.a,D.d,D.lower.le,D.upper,t⟩

end Scheme

end
end Heal.Split.Sample

/-! ## ChargeF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section

open Count

namespace Scheme
variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)


abbrev Sources := Row (D.s.Key D.S)
def candidates := family D.N (D.s.L/2)
def inputs (x : D.Sources) := fun i => label D.S (x i).1
def noise (x : D.Sources) : D.s.Noise := fun j i => (x i).2 j
def source (x : D.Sources) := D.s.matrix D.t (D.inputs x) (D.noise x)
def images (x : D.Sources) := Action.orbit (modFrame D.s.h (D.source x))
def relevant (x : D.Sources) (Y : Mat) :=
  permitted D.s D.t D.S x ∧ modFrame D.s.h Y ∈ D.images x
def test (x : D.Sources) (Y : Mat) := risk D.S x (width r) D.N D.q Y
def aux (Y : Mat) := W (normForm D.ν) Y
def charge (x : D.Sources) (Y : Mat) :=
  if D.relevant x Y then D.aux Y * D.test x Y / (D.images x).card else 0
def denom : ℝ := (D.q:ℝ)^3 * (colors (width r):ℝ)^3

lemma denom_pos : 0 < D.denom := by
  have b := D.prime.pos
  have k := colors_pos D.u.pos
  unfold denom
  positivity

set_option maxHeartbeats 800000 in
lemma charge_eq (x : D.Sources) (Y : Mat) :
    D.denom * term D.s D.t D.S (normForm D.ν) D.N (width r) Y x = D.charge x Y := by
  unfold charge term weight
  have v : D.images x = Action.orbit (D.s.encode D.t D.S ∘ x) := rfl
  rw [relevant,v]
  split
  · unfold aux W test risk U lastRate denom
    change (_:ℝ) * (_ * _ / _) = (_ * _) * (_ * avg (fun g =>
      yes (lastThree D.s D.S D.N (width r) D.q Y x g))) / _
    ring
  rw [mul_zero]

theorem normalized :
    D.denom * D.triples = ∑ x : D.Sources, ∑ Y ∈ D.candidates, D.charge x Y := by
  unfold triples cost total
  rw [mul_sum,sum_comm (s:=univ)]
  apply sum_congr rfl
  intro Y _
  rw [mul_sum]
  exact sum_congr rfl fun x _ => D.charge_eq x Y

end Scheme

end
end Heal.Split.Sample

/-! ## LiveF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section

open Count

namespace Scheme
variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)


def live (x : D.Sources) :=
  D.candidates.filter (fun Y => D.relevant x Y ∧ det Y ≠ 0)
def dead (x : D.Sources) :=
  D.candidates.filter (fun Y => D.relevant x Y ∧ det Y = 0)
def chosenDet (x : D.Sources) := D.s.signed (D.s.J D.t (D.inputs x) (D.noise x))
def filtered (x : D.Sources) := permitted D.s D.t D.S x ∧ D.s.refined D.t (D.inputs x) (D.noise x)

lemma coords_nz (x : D.Sources) :
    nz (xs (D.inputs x)) ∧ nz (ys (D.inputs x)) := by
  constructor
  · intro i b
    exact D.a.nonzero (b ▸ (x i).1.1.property)
  intro i b
  exact D.a.nonzero (b ▸ (x i).1.2.property)

lemma narrow {Y : Mat} (e : Y ∈ D.candidates) :
    inBox D.N Y ∧ Function.Injective Y ∧ 2*|det Y| ≤ (D.s.L:ℤ) ∧ (det Y).natAbs < D.q := by
  obtain ⟨a,b,c⟩ := family_iff.mp e
  have l := D.window
  rw [← Int.natCast_natAbs] at c
  exact ⟨a,b,by rw [← Int.natCast_natAbs];omega,by omega⟩

lemma compatible {x : D.Sources} {Y : Mat} (e : Y ∈ D.candidates) (g : D.relevant x Y) :
    det Y = D.chosenDet x ∧ D.filtered x := by
  obtain ⟨a,b⟩ := D.coords_nz x
  obtain ⟨d,h⟩ := restrict_orbit D.s D.t (D.noise x) Y a b (D.narrow e).2.2.1 g.2
  exact ⟨d,g.1,h⟩

lemma live_count (x : D.Sources) :
    ((D.live x).card:ℝ)*(D.s.h:ℝ)^8 ≤ 4^8 * D.s.D₂ (D.source x) *
      (latticeConstant*(2*(D.N:ℝ))^6*sigma (D.chosenDet x).natAbs)*(D.images x).card := by
  have e : 23040^14 ≤ r := le_trans (by decide : 23040^14 ≤ start) D.large
  obtain ⟨a,b⟩ := D.coords_nz x
  exact at_scale D.u e D.t (D.noise x) a b
    (fun _ h => (D.narrow (mem_filter.mp h).1).1)
    (fun _ h => (mem_filter.mp h).2.1.2)
    (fun _ h => (D.narrow (mem_filter.mp h).1).2.2.1)
    (fun _ h => (mem_filter.mp h).2.2)

end Scheme

end
end Heal.Split.Sample

/-! ## LiveCost -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section

open Count

namespace Scheme
variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)


lemma rate_bound (x : D.Sources) {Y : Mat} (h : Y ∈ D.live x) :
    D.aux Y ≤ 4 ∧ D.test x Y ≤ 1 := by
  letI : NeZero (width r) := ⟨D.u.pos.ne'⟩
  obtain ⟨b,_,e⟩ := mem_filter.mp h
  have g := D.narrow b
  have f := mod_distinct e g.2.2.2
  refine ⟨W_distinct D.nonsq f,?_⟩
  have z := equation14 (m:=width r) (keys D.S x D.q Y) (spacing D.N D.s.h D.q)
    (w:=tests D.S x (width r) D.N Y) (fun i => small_vec D.u (g.1 i) _)
  exact z.1 (fun _ _ a => f (congrArg Prod.snd a))

lemma live_charge (x : D.Sources) {Y : Mat} (h : Y ∈ D.live x) :
    D.charge x Y ≤ 4/(D.images x).card := by
  obtain ⟨a,b⟩ := D.rate_bound x h
  have v : 0 ≤ D.aux Y := mul_nonneg (by positivity) (prob_nn _)
  rw [charge,if_pos (mem_filter.mp h).2.1]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_right v b).trans a

def fee (x : D.Sources) : ℝ :=
  if D.filtered x ∧ D.chosenDet x ≠ 0 then (D.s.D₂ (D.source x):ℝ) * sigma (D.chosenDet x).natAbs
  else 0

def coefficient : ℝ := 4^9*latticeConstant*2^6

lemma fee_nn (x : D.Sources) : 0 ≤ D.fee x := by
  unfold fee
  split
  · exact mul_nonneg (by positivity) (sigma_nn _)
  exact le_rfl

lemma coeff_pos : 0 < coefficient := by unfold coefficient latticeConstant;positivity

end Scheme

end
end Heal.Split.Sample

/-! ## NonzeroF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section

open Count

namespace Scheme
variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)


def firstPart (x : D.Sources) := ∑ Y ∈ D.live x, D.charge x Y
def secondPart (x : D.Sources) := ∑ Y ∈ D.dead x, D.charge x Y

lemma count_rate (x : D.Sources) : D.firstPart x ≤ ((D.live x).card:ℝ) * (4 / (D.images x).card) := by
  have z := sum_le_sum (s:=D.live x) (fun Y h => D.live_charge x h)
  simpa only [sum_const,nsmul_eq_mul] using z

set_option maxHeartbeats 800000 in
theorem nonzero_cost (x : D.Sources) :
    D.firstPart x * (D.s.h:ℝ)^8 ≤ coefficient * (D.N:ℝ)^6 * D.fee x := by
  by_cases z : (D.live x).Nonempty
  · obtain ⟨Y,m⟩ := z
    obtain ⟨b,t,e⟩ := mem_filter.mp m
    obtain ⟨j,v⟩ := D.compatible b t
    rw [fee,if_pos (show D.filtered x ∧ D.chosenDet x ≠ 0 from ⟨v,j ▸ e⟩)]
    have l : (0:ℝ) < (D.images x).card := Nat.cast_pos.mpr (orbit_pos _)
    apply (mul_le_mul_of_nonneg_right (D.count_rate x) (by positivity : (0:ℝ) ≤ (D.s.h:ℝ)^8)).trans
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ l,coefficient]
    apply le_trans (b:=4*(((D.live x).card:ℝ) * (D.s.h:ℝ)^8))
    · exact le_of_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (D.live_count x) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
  rw [firstPart,not_nonempty_iff_eq_empty.mp z,sum_empty,zero_mul]
  exact mul_nonneg (mul_nonneg coeff_pos.le (by positivity)) (D.fee_nn _)

lemma parts (x : D.Sources) :
    (∑ Y ∈ D.candidates, D.charge x Y) = D.firstPart x + D.secondPart x := by
  rw [firstPart,secondPart,live,dead,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro Y _
  by_cases e : D.relevant x Y
  · by_cases a : det Y = 0 <;> simp [e,a]
  simp [e,charge]

theorem split_bound :
    D.denom * D.triples * (D.s.h:ℝ)^8 ≤ coefficient * (D.N:ℝ)^6 * ∑ x, D.fee x +
      (∑ x, D.secondPart x) * (D.s.h:ℝ)^8 := by
  rw [normalized]
  simp only [parts,sum_add_distrib,add_mul]
  apply add_le_add_right
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun x _ => D.nonzero_cost x

end Scheme

end
end Heal.Split.Sample

/-! ## NormalizeF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section

open Count

namespace Scheme
variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)


def size := (D.S.card^2*D.s.F)^3

lemma scale_upper :
    D.N^6 * D.size ≤ D.P * (D.q^3 * colors (width r)^3) * D.s.h^8 * r^2 := by
  have g : D.S.card ≤ r := card_le_univ D.S |>.trans_eq (ZMod.card _)
  have e : r^18*D.s.F ≤ D.s.h := by
    apply le_trans _ D.u.modulus.1
    rw [D.u.volume,show 180^7*r*(r*width r)^17=180^7*(r^18*width r^17) by ring]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have f : width r ^2 ≤ colors (width r) := Nat.le_mul_of_pos_left _ (by decide : 0<800)
  have t : D.N^3 ≤ r^156*D.s.F^3*width r^4 := Project.cube_bound _ _ _
  calc
    _ = (D.N^3)^2 * (D.S.card^2*D.s.F)^3 := by rw [← pow_mul];rfl
    _ ≤ (r^156*D.s.F^3*width r^4)^2 * (r^2*D.s.F)^3 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left t _) (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left g _)) _)
    _ = D.P * ((r^34)^3 * (width r^2)^3) * (r^18*D.s.F)^8 * r^2 := by
      unfold P Project.pop;ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left D.lower.le _)
        (Nat.pow_le_pow_left f _))) (Nat.pow_le_pow_left e _))

lemma scale_cast :
    (D.N:ℝ)^6 * D.size ≤ (D.P:ℝ) * D.denom * (D.s.h:ℝ)^8 * (r:ℝ)^2 := by
  unfold denom
  exact_mod_cast D.scale_upper

def DivisorCost (C : ℝ) := (r:ℝ)^2 * ∑ x, D.fee x ≤ C * D.size
def SingularCost (C : ℝ) :=
  (r:ℝ)^2 * ((∑ x, D.secondPart x) * (D.s.h:ℝ)^8) ≤ C * (D.N:ℝ)^6 * D.size

theorem transfer {B C : ℝ} (v : 0<B) (z : 0<C) (a : D.DivisorCost B) (b : D.SingularCost C) :
    D.triples ≤ (coefficient*B+C)*D.P := by
  have w := D.denom_pos
  have u := coeff_pos
  have j := hr.out.pos
  have t : 0 < D.s.h := Nat.mul_pos j D.s.Lpos
  have p : 0 < D.denom * (D.s.h:ℝ)^8 * (r:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_right _ p
  calc
    _ = (r:ℝ)^2 * (D.denom * D.triples * (D.s.h:ℝ)^8) := by ring
    _ ≤ (r:ℝ)^2 * (coefficient*(D.N:ℝ)^6 * ∑ x, D.fee x +
         (∑ x, D.secondPart x) * (D.s.h:ℝ)^8) :=
      mul_le_mul_of_nonneg_left D.split_bound (by positivity)
    _ = coefficient*(D.N:ℝ)^6*((r:ℝ)^2 * ∑ x, D.fee x) +
        (r:ℝ)^2*((∑ x, D.secondPart x) * (D.s.h:ℝ)^8) := by ring
    _ ≤ coefficient*(D.N:ℝ)^6*(B*D.size) + C*(D.N:ℝ)^6*D.size :=
      add_le_add (mul_le_mul_of_nonneg_left a (by positivity)) b
    _ = (coefficient*B+C)*((D.N:ℝ)^6*D.size) := by ring
    _ ≤ (coefficient*B+C)*((D.P:ℝ)*D.denom*(D.s.h:ℝ)^8*(r:ℝ)^2) :=
      mul_le_mul_of_nonneg_left D.scale_cast (by positivity)
    _ = _ := by ring

end Scheme

end
end Heal.Split.Sample

/-! ## ReductionF -/

namespace Heal.Split.Sample
open Finset Action
open scoped Classical
noncomputable section


open Scheme Select

def Remaining := ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ r₀ : ℕ,
  ∀ r : ℕ, r₀ ≤ r → ∀ h : Fact r.Prime, r%3 = 1 →
    ∃ D : @Scheme r h, D.DivisorCost B ∧ D.SingularCost C

theorem remaining_budget (a : Remaining) : FiniteBudget := by
  obtain ⟨B,C,v,z,r₀,t⟩ := a
  have u := coeff_pos
  refine ⟨coefficient*B+C,by positivity,r₀,?_⟩
  intro r g h p
  obtain ⟨D,l,k⟩ := t r g h p
  exact D.within (D.transfer v z l k)

theorem from_estimates (a : Remaining) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Config n (K * target n) :=
  Progression.from_finite (remaining_budget a)

end
end Heal.Split.Sample

/-! ## TauProd -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section

def tau (n : ℕ) := n.divisors.card

lemma tau_mul {m n : ℕ} (u : 0<m) (v : 0<n) : tau (m*n) ≤ tau m * tau n := by
  let f (p : ℕ × ℕ) := p.1*p.2
  have e : (m*n).divisors ⊆ (m.divisors ×ˢ n.divisors).image f := by
    intro d t
    obtain ⟨i,j,a,b,c⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp t).1
    exact mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨a,u.ne'⟩,Nat.mem_divisors.mpr ⟨b,v.ne'⟩⟩,c⟩
  exact (card_le_card e).trans (card_image_le.trans_eq (card_product ..))

lemma tau_pow {p : ℕ} (b : p.Prime) (j : ℕ) : tau (p^j) ≤ j+1 := by
  unfold tau
  rw [Nat.divisors_prime_pow b]
  rw [card_map,card_range]

lemma tau_prod (S : Finset ℕ) (e : ℕ → ℕ) (w : ∀ p ∈ S, p.Prime) :
    tau (∏ p ∈ S, p^(e p)) ≤ ∏ p ∈ S, (e p+1) := by
  induction S using Finset.induction_on with
  | empty => simp [tau]
  | @insert p s h ih =>
    have a := w p (mem_insert_self ..)
    have k := fun t (g : t ∈ s) => w t (mem_insert_of_mem g)
    have v := Finset.prod_pos (s:=s) (f:=fun i => i^(e i))
      (fun i t => pow_pos (k i t).pos _)
    rw [prod_insert h,prod_insert h]
    exact (tau_mul (pow_pos a.pos (e p)) v).trans (Nat.mul_le_mul (tau_pow a _) (ih k))

lemma aux_pow {k : ℕ} (v : 0<k) (j : ℕ) : (j+1)^k ≤ k^k*2^j := by
  have q : j < (j/k+1)*k := (Nat.div_lt_iff_lt_mul v).mp (by omega)
  have x : j+1 ≤ k*2^(j/k) := by
    rw [mul_comm]
    exact (show j+1 ≤ (j/k+1)*k from q).trans (Nat.mul_le_mul_right k
      (show j/k+1 ≤ 2^(j/k) from Nat.lt_two_pow_self))
  apply (Nat.pow_le_pow_left x k).trans
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self j k))

lemma tau_local {k p : ℕ} (v : 0<k) (h : p.Prime) (j : ℕ) :
    (j+1)^k ≤ (if p<2^k then k^k else 1) * p^j := by
  split
  · exact (aux_pow v j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.two_le _))
  rename_i b
  rw [one_mul]
  apply (Nat.pow_le_pow_left (show j+1 ≤ 2^j from Nat.lt_two_pow_self) k).trans
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (le_of_not_gt b) _

end
end Heal.Split.DivMean

/-! ## TauBound -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section

def multiplier (k : ℕ) := k ^ (2^k)
lemma mult_pos {k : ℕ} (a : 0 < k) : 0 < multiplier k := pow_pos a _

lemma total_local (S : Finset ℕ) (e : ℕ → ℕ) (w : ∀ p ∈ S, p.Prime)
    {k : ℕ} (v : 0<k) :
    tau (∏ p ∈ S, p^(e p)) ^ k ≤ multiplier k ^ k * ∏ p ∈ S, p^(e p) := by
  apply (Nat.pow_le_pow_left (tau_prod S e w) k).trans
  rw [← prod_pow]
  apply (prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h => tau_local v (w p h) (e p))).trans
  rw [prod_mul_distrib,← prod_filter,prod_const,multiplier,← pow_mul k (2^k) k,Nat.mul_comm (2^k) k,pow_mul]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (pow_pos v _)
  have u : S.filter (fun p => p < 2^k) ⊆ range (2^k) :=
    fun i h => mem_range.mpr (mem_filter.mp h).2
  exact (card_le_card u).trans_eq (card_range _)

theorem tau_bound {k n : ℕ} (a : 0<k) : tau n ^ k ≤ multiplier k ^ k * n := by
  by_cases z : n = 0
  · simp [tau,z,zero_pow a.ne']
  have u : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.factorization_prod_pow_eq_self z
  have t := total_local n.primeFactors (fun p => n.factorization p)
    (fun _ h => (Nat.mem_primeFactors.mp h).1) a
  rwa [u] at t

lemma tau_root {k n m : ℕ} (a : 0<k) (h : n ≤ m^k) :
    tau n ≤ multiplier k * m := by
  apply le_of_pow_le_pow_left₀ a.ne' (Nat.zero_le _)
  rw [mul_pow]
  exact (tau_bound a).trans (Nat.mul_le_mul_left _ h)

end
end Heal.Split.DivMean

/-! ## TailF -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


def short (m n : ℕ) := ∑ d ∈ Ico 1 m, if d ∣ n then 1/(d:ℝ) else 0
lemma short_nn (m n : ℕ) : 0 ≤ short m n := by
  unfold short;apply sum_nonneg;intro d _;split <;> positivity

lemma divisor_tail {m n k : ℕ} (a : 0<k) (e : 0<m) (h : n ≤ m^k) :
    sigma n ≤ short m n + multiplier k := by
  by_cases z : n = 0
  · rw [z]
    have b := short_nn m 0
    simp only [sigma,Nat.divisors_zero,sum_empty]
    positivity
  unfold sigma short
  rw [← sum_filter]
  have u : (Ico 1 m).filter (fun d => d ∣ n) = n.divisors.filter (fun d => d < m) := by
    ext d
    simp only [mem_filter,mem_Ico,Nat.mem_divisors]
    exact ⟨fun b => ⟨⟨b.2,z⟩,b.1.2⟩, fun b => ⟨⟨Nat.pos_of_dvd_of_pos b.1.1 (Nat.pos_of_ne_zero z),b.2⟩,b.1.1⟩⟩
  rw [u,← sum_filter_add_sum_filter_not n.divisors (fun d => d<m) (fun d => 1/(d:ℝ))]
  apply add_le_add_left
  apply le_trans (b:=∑ _d ∈ n.divisors, 1/(m:ℝ))
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => ¬i<m) n.divisors) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro i g
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_of_not_gt (mem_filter.mp g).2)
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
  exact_mod_cast tau_root a h

end
end Heal.Split.DivMean

/-! ## SpacedF -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {m d : ℕ}

lemma separated {i j : ℕ} (p : 0<d) (g : (d:ℤ) ∣ (i:ℤ)-j) (h : i/d=j/d) : i=j := by
  have b := Nat.mod_lt i p
  have c := Nat.mod_lt j p
  have l := Nat.div_add_mod i d
  have k := Nat.div_add_mod j d
  rw [h] at l
  have e : |(i:ℤ)-j| < d := by rw [abs_lt];omega
  by_contra v
  have u := Int.natAbs_dvd_natAbs.mpr g
  rw [Int.natAbs_natCast] at u
  have x := Nat.le_of_dvd (Int.natAbs_pos.mpr (show (i:ℤ)-j ≠ 0 by omega)) u
  rw [← Int.natCast_natAbs] at e
  omega

lemma spaced_count (p : 0<d) (v : d≤m) (S : Finset (Fin m))
    (y : ∀ i ∈ S, ∀ j ∈ S, (d:ℤ) ∣ ((i.val:ℤ) - j.val)) :
    S.card*d ≤ 2*m := by
  have f : S.card ≤ (range (m/d+1)).card := by
    apply card_le_card_of_injOn (fun i => i.val / d)
    · intro i _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
    intro i h j u g
    exact Fin.ext (separated p (y i h j u) g)
  rw [card_range] at f
  apply (Nat.mul_le_mul_right d f).trans
  rw [Nat.add_mul,one_mul,two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) v

end
end Heal.Split.DivMean

/-! ## GcdF -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {m d : ℕ}

lemma cancel_int {x y : ℤ} (v : Nat.Coprime d x.natAbs) (t : (d:ℤ) ∣ x*y) :
    (d:ℤ) ∣ y := by
  have h := Int.natAbs_dvd_natAbs.mpr t
  rw [Int.natAbs_natCast,Int.natAbs_mul] at h
  exact Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact v.dvd_of_dvd_mul_left h)

lemma cancel_gcd (p : 0 < d) {x y : ℤ} (t : (d:ℤ) ∣ x*y) :
    ((d / d.gcd x.natAbs : ℕ):ℤ) ∣ y := by
  let g := d.gcd x.natAbs
  have a : 0 < g := Nat.gcd_pos_of_pos_left _ p
  have h := Int.natAbs_dvd_natAbs.mpr t
  rw [Int.natAbs_natCast,Int.natAbs_mul] at h
  have l := Nat.coprime_div_gcd_div_gcd (m := d) (n := x.natAbs) a
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  apply l.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left a
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact h

def fiber (m d : ℕ) (f : Fin m → ℤ) := univ.filter (fun i => (d:ℤ) ∣ f i)

lemma linear_count (p : 0<d) (v : d ≤ m) (f : Fin m → ℤ) (b : ℤ)
    (l : ∀ i j, f i - f j = b * ((i.val:ℤ) - j.val)) :
    (fiber m d f).card * (d / d.gcd b.natAbs) ≤ 2*m := by
  have h : 0 < d / d.gcd b.natAbs :=
    Nat.div_pos (Nat.le_of_dvd p (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ p)
  apply spaced_count h ((Nat.div_le_self ..).trans v)
  intro i e j a
  apply cancel_gcd (x:=b) p
  rw [← l]
  exact dvd_sub (mem_filter.mp e).2 (mem_filter.mp a).2

end
end Heal.Split.DivMean

/-! ## MixedF -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {m d : ℕ} {A : ℤ} {F : Fin m → Fin m → ℤ} {B : Fin m → ℤ}

def classes (m d g : ℕ) (B : Fin m → ℤ) := univ.filter (fun i => d.gcd (B i).natAbs = g)

lemma class_count (p : 0<d) (v : d ≤ m) {g : ℕ} (u : g ∣ d)
    (c : Nat.Coprime d A.natAbs)
    (b : ∀ i j, B i - B j = A * ((i.val:ℤ)-j.val)) :
    (classes m d g B).card * g ≤ 2*m := by
  have l := Nat.pos_of_dvd_of_pos u p
  have s (i) (h : i ∈ classes m d g B) : (g:ℤ) ∣ B i := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast,← (mem_filter.mp h).2]
    exact Nat.gcd_dvd_right .. 
  apply spaced_count l ((Nat.le_of_dvd p u).trans v)
  intro i e j h
  apply cancel_int (x:=A) (c.coprime_dvd_left u)
  rw [← b]
  exact dvd_sub (s i e) (s j h)

lemma one_class (p : 0<d) (v : d ≤ m) {g : ℕ} (u : g ∣ d)
    (c : Nat.Coprime d A.natAbs)
    (b : ∀ i j, B i - B j = A * ((i.val:ℤ)-j.val))
    (l : ∀ i j k, F i j - F i k = B i * ((j.val:ℤ)-k.val)) :
    (∑ i ∈ classes m d g B, (fiber m d (F i)).card) * d ≤ 4*m^2 := by
  let s := classes m d g B
  have w (i : Fin m) (e : i ∈ s) : (fiber m d (F i)).card * d ≤ 2*m*g := by
    have t := linear_count p v (F i) (B i) (l i)
    rw [(mem_filter.mp e).2] at t
    exact le_trans (by rw [mul_assoc,Nat.div_mul_cancel u]) (Nat.mul_le_mul_right g t)
  rw [sum_mul]
  apply (sum_le_sum w).trans
  rw [sum_const,smul_eq_mul]
  calc
    _ = 2*m*((classes m d g B).card*g) := by unfold s;ring
    _ ≤ 2*m*(2*m) := Nat.mul_le_mul_left _ (class_count p v u c b)
    _ = _ := by ring

theorem mixed_count (p : 0<d) (v : d ≤ m) (c : Nat.Coprime d A.natAbs)
    (b : ∀ i j, B i - B j = A * ((i.val:ℤ)-j.val))
    (l : ∀ i j k, F i j - F i k = B i * ((j.val:ℤ)-k.val)) :
    (∑ i, (fiber m d (F i)).card) * d ≤ tau d * (4*m^2) := by
  have e : (∑ g ∈ d.divisors, ∑ i ∈ classes m d g B, (fiber m d (F i)).card) =
      ∑ i, (fiber m d (F i)).card := by
    simp only [classes,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have h : d.gcd (B i).natAbs ∈ d.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,p.ne'⟩
    simp [h]
  rw [← e,sum_mul]
  have t := sum_le_sum (s:=d.divisors) fun g h => one_class p v (Nat.mem_divisors.mp h).1 c b l
  simpa only [sum_const,smul_eq_mul,tau] using t

end
end Heal.Split.DivMean

/-! ## TauSum -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


theorem tau_square (m : ℕ) :
    (∑ d ∈ Ico 1 m, (tau d:ℝ) * (1/(d:ℝ))^2) ≤ 4 := by
  let s := (Ico 1 m).sigma (fun d => d.divisors)
  let P := Icc 1 m ×ˢ Icc 1 m
  let f := fun v : Σ _ : ℕ, ℕ => (v.2,v.1/v.2)
  let g := fun u : ℕ × ℕ => (1/(u.1:ℝ))^2*(1/(u.2:ℝ))^2
  have h (v) (t : v ∈ s) : v.2*(v.1/v.2)=v.1 :=
    Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp t).2).1
  have z : s.image f ⊆ P := by
    apply image_subset_iff.mpr
    intro v t
    have b := mem_Ico.mp (mem_sigma.mp t).1
    have p := Nat.pos_of_mem_divisors (mem_sigma.mp t).2
    have a := Nat.le_of_dvd b.1 (Nat.mem_divisors.mp (mem_sigma.mp t).2).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨p,a.trans b.2.le⟩,mem_Icc.mpr ⟨Nat.div_pos a p,
      (Nat.div_le_self ..).trans b.2.le⟩⟩
  have u : Set.InjOn f s := by
    rintro ⟨a,b⟩ t ⟨c,d⟩ e y
    have l : a=c := (h _ t).symm.trans ((congrArg (fun w : ℕ × ℕ => w.1*w.2) y).trans (h _ e))
    have k : b=d := congrArg Prod.fst y
    rw [l,k]
  calc
    _ = ∑ v ∈ s, (1/(v.1:ℝ))^2 := by
      rw [sum_sigma]
      simp only [sum_const,nsmul_eq_mul,tau]
    _ = ∑ p ∈ s.image f, g p := by
      rw [sum_image u]
      apply sum_congr rfl
      intro v b
      simp only [g,f,← mul_pow,div_mul_div_comm,one_mul,← Nat.cast_mul,h v b]
    _ ≤ ∑ p ∈ P, g p := sum_le_sum_of_subset_of_nonneg z (fun _ _ _ => by unfold g;positivity)
    _ = (∑ i ∈ Icc 1 m, (1/(i:ℝ))^2)^2 := by
      rw [sum_product,pow_two,sum_mul]
      simp only [g,mul_sum]
    _ ≤ _ := by
      have p : 0 ≤ ∑ i ∈ Icc 1 m, (1/(i:ℝ))^2 := sum_nonneg fun _ _ => sq_nonneg _
      exact (pow_le_pow_left₀ p (inv_squares m) 2).trans_eq (by norm_num)

end
end Heal.Split.DivMean

/-! ## MeanMixed -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {m d : ℕ} {A : ℤ} {F : Fin m → Fin m → ℤ} {B : Fin m → ℤ}

lemma one_modulus (p : 0<d) (v : d ≤ m) (c : Nat.Coprime d A.natAbs)
    (b : ∀ i j, B i - B j = A * ((i.val:ℤ)-j.val))
    (l : ∀ i j k, F i j - F i k = B i * ((j.val:ℤ)-k.val)) :
    (∑ i, ∑ j, if d ∣ (F i j).natAbs then 1/(d:ℝ) else 0) ≤
      (tau d:ℝ) * (1/(d:ℝ))^2 * (4*(m:ℝ)^2) := by
  have e (i : Fin m) : (∑ j, if d ∣ (F i j).natAbs then 1/(d:ℝ) else 0) =
      ((fiber m d (F i)).card:ℝ) * (1/(d:ℝ)) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have u : (univ.filter fun j => d ∣ (F i j).natAbs) = fiber m d (F i) := by
      ext j
      simp only [fiber,mem_filter,mem_univ,true_and,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    rw [u]
  simp only [e,← sum_mul]
  have g : (∑ i, ((fiber m d (F i)).card:ℝ))*d ≤ (tau d:ℝ)*(4*(m:ℝ)^2) := by
    exact_mod_cast mixed_count p v c b l
  apply le_trans _ (show _ ≤ (tau d:ℝ)*(1/(d:ℝ))^2*(4*(m:ℝ)^2) from
    (mul_le_mul_of_nonneg_right g (sq_nonneg (1/(d:ℝ)))).trans_eq (by ring))
  exact le_of_eq (by field_simp;ring)

theorem short_sum (c : ∀ d : ℕ, 0<d → d<m → Nat.Coprime d A.natAbs)
    (b : ∀ i j, B i - B j = A * ((i.val:ℤ)-j.val))
    (l : ∀ i j k, F i j - F i k = B i * ((j.val:ℤ)-k.val)) :
    (∑ i, ∑ j, short m (F i j).natAbs) ≤ 16*(m:ℝ)^2 := by
  unfold short
  conv_lhs => arg 2;ext i;rw [sum_comm]
  rw [sum_comm]
  have y := sum_le_sum (s:=Ico 1 m) fun d h =>
    one_modulus (mem_Ico.mp h).1 (mem_Ico.mp h).2.le (c d (mem_Ico.mp h).1 (mem_Ico.mp h).2) b l
  rw [← sum_mul] at y
  exact y.trans ((mul_le_mul_of_nonneg_right (tau_square m)
    (by positivity : (0:ℝ) ≤ 4*(m:ℝ)^2)).trans_eq (by ring))

theorem mixed_mean {k : ℕ} (a : 0<k) (e : 0<m)
    (c : ∀ d : ℕ, 0<d → d<m → Nat.Coprime d A.natAbs)
    (b : ∀ i j, B i - B j = A * ((i.val:ℤ)-j.val))
    (l : ∀ i j k, F i j - F i k = B i * ((j.val:ℤ)-k.val))
    (h : ∀ i j, (F i j).natAbs ≤ m^k) :
    avg (fun i => avg (fun j => sigma (F i j).natAbs)) ≤ 16 + multiplier k := by
  letI : NeZero m := ⟨e.ne'⟩
  apply (avg_mono fun i => avg_mono fun j => divisor_tail a e (h i j)).trans
  simp only [avg_add,avg_const]
  apply add_le_add_right
  simp only [avg,Fintype.card_fin,← Sample.sum_div,div_div]
  rw [div_le_iff₀ (by positivity),← pow_two]
  exact short_sum c b l

end
end Heal.Split.DivMean

/-! ## EditAvg -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {α β γ : Type}
def redraw (e : Edit α β) : (α × β) ≃ (α × β) where
  toFun x := (e.put x.1 x.2,e.get x.1)
  invFun x := (e.put x.1 x.2,e.get x.1)
  left_inv x := by simp [e.erase,e.replace,e.restore]
  right_inv x := by simp [e.erase,e.replace,e.restore]

lemma edit_avg [Fintype α] [Fintype β] [Nonempty β] (e : Edit α β) (f : α → ℝ) :
    avg f = avg (fun x => avg (fun i => f (e.put x i))) := by
  have t := avg_equiv (redraw e) (fun x => f x.1)
  rw [avg_prod,avg_prod (fun x => f x.1)] at t
  simp only [avg_const] at t
  exact t.symm

lemma two_edits [Fintype α] [Fintype β] [Nonempty β] [Nonempty α]
    (e v : Edit α β) (f : α → ℝ) {C : ℝ}
    (h : ∀ x, avg (fun i => avg (fun j => f (v.put (e.put x i) j))) ≤ C) :
    avg f ≤ C := by
  rw [edit_avg v,edit_avg e]
  exact avg_le_const h

end
end Heal.Split.DivMean

/-! ## SiteSlope -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r) (p : Row (Point (ZMod r)))
   (w : s.Noise)

def base (i : s.Axis) := (s.axis false true).put w i
def varied (i j : s.Axis) := (s.axis true false).put (base s w i) j
def detAt (i j : s.Axis) := s.signed (s.J t p (varied s w i j))
def coef (i : s.Axis) :=
  (r:ℤ) * (s.co 3 * Heal.Split.slope true false (s.block t p (base s w i)))

lemma linear (i j k : s.Axis) : detAt s t p w i j - detAt s t p w i k =
    coef s t p w i * ((j.val:ℤ)-k.val) := by
  unfold detAt varied coef
  have a := s.change_sum t p (base s w i) true false j
  have b := s.change_sum t p (base s w i) true false k
  linear_combination a - b

lemma slope_change (i : s.Axis) :
    Heal.Split.slope true false (s.block t p (base s w i)) =
    Heal.Split.slope true false (s.block t p w) - (r:ℤ) *
      ((i.val:ℤ)-((s.axis false true).get w).val) := by
  have e : (s.raw t 3 (coord 3 (p 0)) (w 3 0)).a = 1 := s.raw_fixed t _ (by decide) _ _
  have a : base s w i 3 0 = w 3 0 := by
    rw [base,s.here,Function.update_of_ne (by decide : (0:Fin 3)≠pick false)]
  have b : base s w i 3 2 = (s.selector true).put (w 3 2) i := by
    rw [base,s.here]
    exact Function.update_self .. 
  unfold Heal.Split.slope Params.block
  simp only [Bool.not_true,ite_true,Bool.false_eq_true,ite_false,show pick false=2 from rfl,
    a,b,s.change_raw,changeEntry,e,one_mul,sub_add_eq_sub_sub]
  rfl

def mixed := -((r:ℤ)*(s.co 3)*r)

lemma diff (i j : s.Axis) :
    coef s t p w i - coef s t p w j = mixed s * ((i.val:ℤ)-j.val) := by
  unfold coef mixed
  rw [slope_change,slope_change]
  ring

end
end Heal.Split.DivMean

/-! ## SiteSize -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] {s : Params r} (u : Uniform s (width r)) (g : start ≤ r)

lemma prime_prod {d : ℕ} (h : 0 < d) (e : d < r) : Nat.Coprime d (mixed s).natAbs := by
  have q : Nat.Coprime d r := (hr.out.coprime_iff_not_dvd.mpr
    (fun t => not_le.mpr e (Nat.le_of_dvd h t))).symm
  have c : Nat.Coprime d (s.co 3) := by
    apply Nat.Coprime.prod_right
    intro i _
    exact ((s.prime i).coprime_iff_not_dvd.mpr
      (fun t => not_le.mpr (e.trans (s.bigger i)) (Nat.le_of_dvd h t))).symm
  simp only [mixed,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
  exact (q.mul_right c).mul_right q

include u g in
lemma poly_bound (t : Code r) (p : Row (Point (ZMod r))) (w : s.Noise) :
    (s.signed (s.J t p w)).natAbs ≤ (s.m 3)^68 := by
  have b := s.signed_size (s.J_size t p w)
  rw [← Int.natCast_natAbs] at b
  have a : (s.signed (s.J t p w)).natAbs ≤ s.L := by omega
  have h : r ≤ width r ^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_mul]
    exact u.enough.trans (Nat.pow_le_pow_right u.pos (by decide))
  rw [u.same,show (68:ℕ)=2*34 from rfl,pow_mul]
  exact a.trans ((L_small u g).le.trans (Nat.pow_le_pow_left h _))

def bigC : ℝ := 16 + multiplier 68

lemma bigC_pos : 0 < bigC := add_pos_of_pos_of_nonneg (by norm_num) (Nat.cast_nonneg _)

include u g in
theorem site_mean (t : Code r) (p : Row (Point (ZMod r))) :
    avg (fun w => sigma (s.signed (s.J t p w)).natAbs) ≤ bigC := by
  have h : 0<s.m 3 := s.pos 3
  letI : NeZero (s.m 3) := ⟨h.ne'⟩
  letI : Nonempty s.Noise := ⟨fun j _ => (⟨0,by
    unfold slots;split
    · exact Nat.zero_lt_one
    exact s.pos _⟩,⟨0,s.pos _⟩,⟨0,s.pos _⟩)⟩
  apply two_edits (s.axis false true) (s.axis true false)
  intro w
  have q : s.m 3 ≤ r := (u.same 3).trans_le u.le
  exact mixed_mean (F:=detAt s t p w) (by decide : 0<68) h
    (fun _ a b => prime_prod (s:=s) a (b.trans_le q))
    (diff s t p w) (linear s t p w) (fun i j => poly_bound u g t p (varied s w i j))

end
end Heal.Split.DivMean

/-! ## FixedF -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


lemma harmonic_upper {n : ℕ} (a : 1 ≤ n) :
    ∑ d ∈ Icc 1 n, 1/(d:ℝ) ≤ 1+Real.log n := by
  induction n, a using Nat.le_induction with
  | base => norm_num
  | succ n e ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have j : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from e)
    have t := Real.log_le_sub_one_of_pos (show 0<(n:ℝ)/(n+1:ℝ) by positivity)
    rw [Real.log_div j.ne' (by positivity)] at t
    have b : (n:ℝ)/(n+1:ℝ)-1 = -(1/(n+1:ℝ)) := by field_simp
    rw [b] at t
    linarith

lemma sigma_le_log {n : ℕ} (a : 0 < n) : sigma n ≤ 1 + Real.log n := by
  apply le_trans _ (harmonic_upper a)
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun d h => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,Nat.le_of_dvd a (Nat.mem_divisors.mp h).1⟩
  exact fun _ _ _ => by positivity

lemma sigma_cost {r n : ℕ} (b : 30 < r) (h : n ≤ r^34) :
    sigma n ≤ 35 * Real.log r := by
  have u : (30:ℝ) < r := by exact_mod_cast b
  have w : 1 ≤ Real.log r := by
    apply le_trans _ (Real.log_le_log (show (0:ℝ)<2*2 by norm_num) (by linarith : 2*2 ≤ (r:ℝ)))
    rw [Real.log_mul (by norm_num) (by norm_num)]
    have a := Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [Real.log_inv] at a
    linarith
  by_cases e : n=0
  · rw [e,sigma,Nat.divisors_zero,sum_empty]
    linarith
  have z := Nat.pos_of_ne_zero e
  have t := Real.log_le_log (show 0<(n:ℝ) by positivity) (by exact_mod_cast h : (n:ℝ)≤(r:ℝ)^34)
  rw [Real.log_pow] at t
  norm_num at t
  linarith [sigma_le_log z]

end
end Heal.Split.DivMean

/-! ## ByLabels -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)
abbrev LPair := Row ↥D.S × Row ↥D.S
def perm : D.Sources ≃ LPair D × D.s.Noise where
  toFun x := ((fun i => (x i).1.1,fun i => (x i).1.2),D.noise x)
  invFun z := fun i => ((z.1.1 i,z.1.2 i),fun j => z.2 j i)
  left_inv _ := rfl
  right_inv _ := rfl

def costAt (p : Row (Point (ZMod r))) (w : D.s.Noise) : ℝ :=
  if (D.s.admitted D.t p w ∧ D.s.refined D.t p w) ∧ D.s.signed (D.s.J D.t p w) ≠ 0
  then (D.s.D₂ (D.s.matrix D.t p w):ℝ)*sigma (D.s.signed (D.s.J D.t p w)).natAbs else 0

lemma by_labels : (∑ x, D.fee x) =
    ∑ a : Row ↥D.S, ∑ b : Row ↥D.S, ∑ w, costAt D (labels a b) w := by
  rw [← Equiv.sum_comp (perm D).symm,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro w _
  unfold Scheme.fee Scheme.filtered costAt
  split
  · rename_i g
    split
    · rfl
    rename_i v
    exact (v g).elim
  rename_i g
  split
  · rename_i v
    exact (g v).elim
  rfl

omit hr in
lemma coord_free {p : Row (Point (ZMod r))} (h : ¬fixedCoord p) (j : Site) :
    ¬ Equal3 (fun i => coord j (p i)) := by
  unfold fixedCoord at h
  rcases not_or.mp h with ⟨a,b⟩
  by_cases e : side j = true
  · simp only [coord,if_pos e];exact b
  simp only [coord,if_neg e];exact a

lemma D_two_le {p : Row (Point (ZMod r))} (v : ∀ i, Grid D.S (p i))
    (h : ¬fixedCoord p) (w : D.s.Noise) (k : D.s.admitted D.t p w) :
    D.s.D₂ (D.s.matrix D.t p w) ≤ 1 := by
  have t := D.s.charge_le D.a v D.t w
  have z (j : Site) : D.s.fee p j (w j) = 1 := if_neg fun b => coord_free h j b.1
  simp only [Params.charge,if_pos k,if_neg (not_or.mp h).1,z,prod_const_one,mul_one] at t
  exact t

end
end Heal.Split.DivMean

/-! ## OneCost -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

omit hr in
lemma noise_card (s : Params r) : Fintype.card s.Noise = s.F^3 := by
  unfold Params.Noise
  rw [Fintype.card_pi]
  simp only [row_card,s.card_digit,prod_pow]
  rfl

lemma sigma_total (p : Row (Point (ZMod r))) :
    ∑ w : D.s.Noise, sigma (D.s.signed (D.s.J D.t p w)).natAbs ≤ bigC * (D.s.F^3:ℕ) := by
  have h := site_mean D.u D.large D.t p
  have f : 0 < D.s.F := by rw [D.u.volume];exact pow_pos D.u.pos _
  rwa [avg,noise_card,div_le_iff₀ (by positivity)] at h

lemma fixed_cost (p : Row (Point (ZMod r))) :
    ∑ w, costAt D p w ≤ (35*Real.log r) * D.s.refinedMass D.t p := by
  rw [Params.refinedMass,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro w _
  have u := D.s.signed_size (D.s.J_size D.t p w)
  rw [← Int.natCast_natAbs] at u
  have b := sigma_cost D.s.large (le_trans
    (show (D.s.signed (D.s.J D.t p w)).natAbs ≤ D.s.L by omega) (L_small D.u D.large).le)
  have v : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr.out.pos)
  unfold costAt
  split
  · rename_i h
    rw [if_pos h.1.2,Params.charge,if_pos h.1.1,mul_comm]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  positivity

def basicCost (s : Params r) (p : Row (Point (ZMod r))) :=
  s.F^3 * expense (xs p) * expense (ys p)

lemma varied_cost {p : Row (Point (ZMod r))} (v : ∀ i, Grid D.S (p i))
    (h : ¬fixedCoord p) :
    ∑ w, costAt D p w ≤ bigC * basicCost D.s p := by
  have z := bigC_pos
  by_cases g : vand (xs p)=0 ∧ vand (ys p)=0
  · obtain ⟨l,k⟩ := not_or.mp h
    simp only [basicCost,expense,premium,if_pos g.1,if_pos g.2,if_neg l,if_neg k,mul_one]
    apply le_trans _ (sigma_total D p)
    apply sum_le_sum
    intro w _
    unfold costAt
    split
    · rename_i t
      exact mul_le_of_le_one_left (sigma_nn _) (by exact_mod_cast D_two_le D v h w t.1.1)
    exact sigma_nn _
  have y (w : D.s.Noise) : costAt D p w = 0 := by
    unfold costAt
    exact if_neg fun q => g ⟨q.1.2.1,q.1.2.2.1⟩
  simp only [y,sum_const_zero]
  exact mul_nonneg z.le (Nat.cast_nonneg _)

lemma label_bound {p : Row (Point (ZMod r))} (v : ∀ i, Grid D.S (p i)) :
    ∑ w, costAt D p w ≤ bigC * basicCost D.s p +
      (35*Real.log r)*(↑(if fixedCoord p then D.s.refinedMass D.t p else 0 : ℕ):ℝ) := by
  by_cases h : fixedCoord p
  · rw [if_pos h]
    exact (fixed_cost D p).trans (le_add_of_nonneg_left (mul_nonneg bigC_pos.le (Nat.cast_nonneg _)))
  rw [if_neg h,Nat.cast_zero,mul_zero,add_zero]
  exact varied_cost D v h

end
end Heal.Split.DivMean

/-! ## DivAll -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def unitSum := ∑ a : Row ↥D.S, ∑ b : Row ↥D.S, basicCost D.s (labels a b)

lemma units : r^2 * unitSum D ≤ 8554^2 * D.size := by
  let E := ∑ a : Row ↥D.S, expense (unpack a)
  have f : unitSum D = D.s.F^3 * E * E := by
    simp only [unitSum,basicCost,
      show ∀ a b : Row ↥D.S, xs (labels a b) = unpack a from fun _ _ => rfl,
      show ∀ a b : Row ↥D.S, ys (labels a b) = unpack b from fun _ _ => rfl,← mul_sum,← sum_mul]
    rfl
  have x : r*E ≤ 8554*D.S.card^3 := weighted_coordinate D.s.large D.d
  calc
    _ = D.s.F^3 * (r*E)^2 := by rw [f];ring
    _ ≤ D.s.F^3 * (8554*D.S.card^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x _)
    _ = _ := by unfold Scheme.size;ring

lemma totals :
    (∑ x, D.fee x) ≤ bigC * unitSum D +
      (35*Real.log r)*constantTotal D.s D.S D.t := by
  rw [by_labels]
  have y := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ =>
    label_bound D (p:=labels a b) (fun i => ⟨(a i).property,(b i).property⟩)
  apply y.trans_eq
  simp only [sum_add_distrib,unitSum,constantTotal,Nat.cast_sum,mul_sum]

def constant : ℝ := bigC * 8554^2 + 35 * (23041^7 * 8554^2)
lemma const_pos : 0 < constant := by
  have u := bigC_pos
  unfold constant
  positivity

theorem divisor_estimate : D.DivisorCost constant := by
  have f : (r:ℝ)^2 * unitSum D ≤ 8554^2 * (D.size:ℝ) := by exact_mod_cast units D
  have g : Real.log r * ((r:ℝ)^2 * constantTotal D.s D.S D.t) ≤
      (23041^7 * 8554^2) * (D.size:ℝ) := by
    have t := log_rank D.u D.a D.d D.t
    unfold Scheme.size
    push_cast at t ⊢
    norm_num
    exact t
  apply (mul_le_mul_of_nonneg_left (totals D) (sq_nonneg (r:ℝ))).trans
  calc
    _ = bigC * ((r:ℝ)^2 * unitSum D) + 35 * (Real.log r * ((r:ℝ)^2 * constantTotal D.s D.S D.t)) := by ring
    _ ≤ bigC * (8554^2 * (D.size:ℝ)) + 35*((23041^7*8554^2)*(D.size:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left f bigC_pos.le)
        (mul_le_mul_of_nonneg_left g (by norm_num))
    _ = constant * D.size := by unfold constant;ring

end
end Heal.Split.DivMean

/-! ## SingOnly -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section

open Select

theorem first_contribution {r : ℕ} [Fact r.Prime] (D : Scheme r) :
    (r:ℝ)^2 * ((∑ x, D.firstPart x) * (D.s.h:ℝ)^8) ≤
      Scheme.coefficient * constant * (D.N:ℝ)^6 * D.size := by
  have g : (∑ x, D.firstPart x) * (D.s.h:ℝ)^8 ≤
      Scheme.coefficient * (D.N:ℝ)^6 * ∑ x, D.fee x := by
    rw [sum_mul,mul_sum]
    exact sum_le_sum fun x _ => D.nonzero_cost x
  have u := Scheme.coeff_pos
  apply (mul_le_mul_of_nonneg_left g (sq_nonneg (r:ℝ))).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (show (r:ℝ)^2 * ∑ x, D.fee x ≤ constant*D.size from
    divisor_estimate D) (by positivity : 0 ≤ Scheme.coefficient * (D.N:ℝ)^6)).trans_eq (by ring)

def SingularSupply := ∃ C : ℝ, 0<C ∧ ∃ r₀ : ℕ,
  ∀ r : ℕ, r₀ ≤ r → ∀ h : Fact r.Prime, r%3 = 1 →
    ∃ D : @Scheme r h, D.SingularCost C

theorem from_singular (a : SingularSupply) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Config n (K * target n) := by
  obtain ⟨C,h,r₀,f⟩ := a
  apply Sample.from_estimates
  refine ⟨constant,C,const_pos,h,r₀,?_⟩
  intro r e b u
  obtain ⟨D,z⟩ := f r e b u
  exact ⟨D,divisor_estimate D,z⟩

end
end Heal.Split.DivMean

/-! ## ZeroMix -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {m : ℕ} [NeZero m] {A : ℤ} {F : Fin m → Fin m → ℤ} {B : Fin m → ℤ}

lemma at_most_one {X : Type} [Fintype X] (P : X → Prop)
    (e : ∀ i j, P i → P j → i=j) :
    avg (fun i => yes (P i)) ≤ 1/(Fintype.card X:ℝ) := by
  rw [avg_yes]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have u : (univ.filter P).card ≤ 1 :=
    card_le_one.mpr fun i a j b => e i j (mem_filter.mp a).2 (mem_filter.mp b).2
  exact_mod_cast u

omit [NeZero m] in
lemma linear_zero (b : ℤ) (f : Fin m → ℤ) (v : b ≠ 0)
    (g : ∀ i j, f i - f j = b*((i.val:ℤ)-j.val)) :
    avg (fun j => yes (f j=0)) ≤ 1/(m:ℝ) := by
  apply le_trans _ (le_of_eq (congrArg (fun n : ℕ => 1/(n:ℝ)) (Fintype.card_fin m)))
  apply at_most_one
  intro i j a c
  have h := g i j
  rw [a,c,sub_zero] at h
  exact Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left v)))

lemma origin_mean (a : A ≠ 0)
    (b : ∀ i j, B i - B j = A * ((i.val:ℤ)-j.val))
    (l : ∀ i j k, F i j - F i k = B i * ((j.val:ℤ)-k.val)) :
    avg (fun i => avg (fun j => yes (F i j = 0))) ≤ 2/(m:ℝ) := by
  have z (i : Fin m) : avg (fun j => yes (F i j = 0)) ≤ yes (B i = 0)+1/(m:ℝ) := by
    by_cases e : B i = 0
    · rw [yes_of e]
      apply avg_le_const
      exact fun j => (yes_le _).trans (le_add_of_nonneg_right (by positivity))
    rw [no_of e,zero_add]
    exact linear_zero (B i) _ e (l i)
  apply (avg_mono z).trans
  rw [avg_add,avg_const]
  exact (add_le_add_right (linear_zero A B a b) _).trans_eq (by ring)

end
end Heal.Split.DivMean

/-! ## SiteZero -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] {s : Params r}

theorem site_zero (t : Code r) (p : Row (Point (ZMod r))) :
    avg (fun w : s.Noise => yes (s.signed (s.J t p w) = 0)) ≤ 2/(s.m 3:ℝ) := by
  letI : NeZero (s.m 3) := ⟨(s.pos 3).ne'⟩
  letI : Nonempty s.Noise := ⟨fun j _ => (⟨0,by
    unfold slots;split
    · exact Nat.zero_lt_one
    exact s.pos _⟩,⟨0,s.pos _⟩,⟨0,s.pos _⟩)⟩
  have x : 0 < s.co 3 := prod_pos (fun i _ => (s.prime i).pos)
  have v := hr.out.pos
  have e : mixed s ≠ 0 := neg_ne_zero.mpr (by positivity)
  apply two_edits (s.axis false true) (s.axis true false)
  intro w
  exact origin_mean (F:=detAt s t p w) e (diff s t p w) (linear s t p w)

theorem log_width (u : Uniform s (width r)) : Real.log r ≤ 2*(s.m 3:ℝ) := by
  have h : r ≤ width r ^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_mul]
    exact u.enough.trans (Nat.pow_le_pow_right u.pos (by decide))
  have p : 0 < r := hr.out.pos
  have q : 0 < width r := u.pos
  have z := Real.log_le_log (by positivity) (by exact_mod_cast h : (r:ℝ) ≤ (width r:ℝ)^2)
  rw [Real.log_pow] at z
  rw [u.same]
  norm_num at z
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<width r by positivity)]

end
end Heal.Split.DivMean

/-! ## RankZero -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def zeroAt (p : Row (Point (ZMod r))) (w : D.s.Noise) : ℝ :=
  if (D.s.admitted D.t p w ∧ D.s.refined D.t p w) ∧ D.s.signed (D.s.J D.t p w) = 0
  then (D.s.D₂ (D.s.matrix D.t p w):ℝ) else 0

lemma total_zero (p : Row (Point (ZMod r))) :
    (∑ w : D.s.Noise, yes (D.s.signed (D.s.J D.t p w)=0)) * Real.log r ≤
      4 * (D.s.F^3:ℕ) := by
  have h := site_zero (s:=D.s) D.t p
  have f : 0 < D.s.F := by rw [D.u.volume];exact pow_pos D.u.pos _
  have q := D.s.pos 3
  have v : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr.out.pos : (1:ℝ)≤r)
  rw [avg,noise_card,div_le_iff₀ (by positivity)] at h
  apply (mul_le_mul h (log_width D.u) v (by positivity)).trans_eq
  field_simp
  ring

lemma fixed_zero (p : Row (Point (ZMod r))) :
    ∑ w, zeroAt D p w ≤ D.s.refinedMass D.t p := by
  rw [Params.refinedMass,Nat.cast_sum]
  apply sum_le_sum
  intro w _
  unfold zeroAt
  split
  · rename_i h
    rw [if_pos h.1.2,Params.charge,if_pos h.1.1]
  exact Nat.cast_nonneg _

lemma varied_zero {p : Row (Point (ZMod r))} (v : ∀ i, Grid D.S (p i))
    (h : ¬fixedCoord p) :
    (∑ w, zeroAt D p w) * Real.log r ≤ 4 * basicCost D.s p := by
  by_cases g : vand (xs p)=0 ∧ vand (ys p)=0
  · obtain ⟨l,k⟩ := not_or.mp h
    simp only [basicCost,expense,premium,if_pos g.1,if_pos g.2,if_neg l,if_neg k,mul_one]
    apply le_trans _ (total_zero D p)
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hr.out.pos : (1:ℝ)≤r))
    apply sum_le_sum
    intro w _
    unfold zeroAt
    split
    · rename_i t
      rw [yes_of t.2]
      exact_mod_cast D_two_le D v h w t.1.1
    exact yes_nn _
  have y (w : D.s.Noise) : zeroAt D p w = 0 := by
    unfold zeroAt
    exact if_neg fun q => g ⟨q.1.2.1,q.1.2.2.1⟩
  simp only [y,sum_const_zero,zero_mul]
  positivity

lemma label_zero {p : Row (Point (ZMod r))} (v : ∀ i, Grid D.S (p i)) :
    (∑ w, zeroAt D p w) * Real.log r ≤ 4 * basicCost D.s p +
      (↑(if fixedCoord p then D.s.refinedMass D.t p else 0 : ℕ):ℝ)*Real.log r := by
  by_cases h : fixedCoord p
  · rw [if_pos h]
    have t := mul_le_mul_of_nonneg_right (fixed_zero D p) (Real.log_nonneg (by exact_mod_cast hr.out.pos : (1:ℝ)≤r))
    exact t.trans (le_add_of_nonneg_left (by positivity))
  rw [if_neg h,Nat.cast_zero,zero_mul,add_zero]
  exact varied_zero D v h

end
end Heal.Split.DivMean

/-! ## SingRank -/

namespace Heal.Split.DivMean
open Finset Sample Count
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)
def rankCost (x : D.Sources) : ℝ :=
  if D.filtered x ∧ D.chosenDet x = 0 then (D.s.D₂ (D.source x):ℝ) else 0

lemma rank_reindex : (∑ x, rankCost D x) =
    ∑ a : Row ↥D.S, ∑ b : Row ↥D.S, ∑ w, zeroAt D (labels a b) w := by
  rw [← Equiv.sum_comp (perm D).symm,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro w _
  unfold rankCost Scheme.filtered zeroAt
  split
  · rename_i g
    split
    · rfl
    rename_i v
    exact (v g).elim
  rename_i g
  split
  · rename_i v
    exact (g v).elim
  rfl

lemma rank_total :
    (∑ x, rankCost D x) * Real.log r ≤ 4 * unitSum D +
      (constantTotal D.s D.S D.t:ℝ)*Real.log r := by
  rw [rank_reindex,sum_mul]
  have y := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ =>
    label_zero D (p:=labels a b) (fun i => ⟨(a i).property,(b i).property⟩)
  simp only [← sum_mul,sum_add_distrib,← mul_sum] at y
  rw [← sum_mul]
  simpa only [unitSum,constantTotal,Nat.cast_sum] using y

def rankConstant : ℝ := 4 * 8554^2 + (23041^7 * 8554^2)

theorem singular_rank :
    (r:ℝ)^2 * ((∑ x, rankCost D x) * Real.log r) ≤ rankConstant * D.size := by
  have f : (r:ℝ)^2 * unitSum D ≤ 8554^2 * (D.size:ℝ) := by exact_mod_cast units D
  have g : Real.log r * ((r:ℝ)^2 * constantTotal D.s D.S D.t) ≤
      (23041^7 * 8554^2) * (D.size:ℝ) := by
    have t := log_rank D.u D.a D.d D.t
    unfold Scheme.size
    push_cast at t ⊢
    norm_num
    exact t
  apply (mul_le_mul_of_nonneg_left (rank_total D) (sq_nonneg (r:ℝ))).trans
  unfold rankConstant
  linarith

end
end Heal.Split.DivMean

/-! ## PrimeMain -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


def main (n p : ℕ) := ∑ j ∈ Icc 1 n, block n (p^j) (plain n)

lemma main_bounds {n p : ℕ} (e : 1≤n) (h : p.Prime) :
    1/(p:ℝ) - 1/(n:ℝ) ≤ main n p ∧ main n p ≤ 1/(p:ℝ) + 1/((p:ℝ)*((p:ℝ)-1)) := by
  have t := one_prime (k:=n) (f:=fun j => block n (p^j) (plain n))
    (A:=block n p (plain n)) (E:=0) e h.two_le (by simp)
    (fun j => by simpa only [Nat.cast_pow] using plain_le (pow_pos h.pos j) e)
  change |main n p - block n p (plain n)| ≤ _ at t
  have a : block n p (plain n) ≤ main n p := by
    have l : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl,e⟩
    have y : ∀ i ∈ Icc 1 n, 0 ≤ block n (p^i) (plain n) := by
      intro i _
      rw [plain_eq (pow_pos h.pos _)]
      positivity
    simpa only [pow_one] using single_le_sum y l
  have j := (abs_le.mp (plain_error h.pos e)).1
  have b := (le_abs_self _).trans (plain_le h.pos e)
  constructor <;> linarith [(abs_le.mp t).2]

lemma log_primorial (n : ℕ) : (∑ p ∈ primes n, Real.log p) ≤ Real.log 4*n := by
  have a (p : ℕ) (w : p ∈ primes n) : (0:ℝ) < p := by exact_mod_cast (mem_primes.mp w).1.pos
  rw [← Real.log_prod _ _ (fun i h => (a i h).ne')]
  have g : (∏ p ∈ primes n, (p:ℝ)) ≤ 4^n := by
    rw [← Nat.cast_prod]
    exact_mod_cast primorial_le_4_pow n
  exact (Real.log_le_log (prod_pos a) g).trans_eq (by rw [Real.log_pow,mul_comm])

lemma prime_sharp {n : ℕ} (e : 1 ≤ n) :
    Real.log n - 3 ≤ ∑ p ∈ primes n, f p ∧ (∑ p ∈ primes n, f p) ≤ Real.log n + Real.log 4 := by
  have t : theta n/n = ∑ p ∈ primes n, Real.log p * main n p := by
    unfold main
    rw [← decompose n (plain n)]
    simp only [plain,← mul_sum,theta];ring
  have w : (0:ℝ) < n := by exact_mod_cast (show 0<n from e)
  have y (p) (v : p ∈ primes n) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (mem_primes.mp v).1.one_lt.le)
  obtain ⟨l,u⟩ := theta_range e
  rw [mul_comm,← le_div_iff₀ w,t] at l
  rw [mul_comm,← div_le_iff₀ w,t] at u
  have a := sum_le_sum (s:=primes n) fun p h =>
    mul_le_mul_of_nonneg_left (main_bounds e (mem_primes.mp h).1).2 (y p h)
  have b := sum_le_sum (s:=primes n) fun p h =>
    mul_le_mul_of_nonneg_left (main_bounds e (mem_primes.mp h).1).1 (y p h)
  simp only [mul_add,sum_add_distrib,mul_one_div] at a
  simp only [mul_sub,sum_sub_distrib,mul_one_div] at b
  have h := (div_le_iff₀ w).mpr (log_primorial n)
  rw [Sample.sum_div] at h
  have c := total_tail e
  simp only [tail,mul_one_div] at c
  unfold f
  constructor <;> linarith

end
end Heal.Split.Progression

/-! ## PrimePool -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


lemma log_two : 31/50 ≤ Real.log 2 := by
  have g {x : ℝ} (a : 0<x) : 1-x ≤ Real.log x⁻¹ := by
    rw [Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos a]
  have h : (2:ℝ)=(4/5:ℝ)⁻¹*(5/6:ℝ)⁻¹*(6/7:ℝ)⁻¹*(7/8:ℝ)⁻¹ := by norm_num
  rw [h,Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [g (by norm_num : (0:ℝ)<4/5),g (by norm_num : (0:ℝ)<5/6),
    g (by norm_num : (0:ℝ)<6/7),g (by norm_num : (0:ℝ)<7/8)]

def pool (n : ℕ) := primes (128*n) \ primes n

lemma pool_iff {n p : ℕ} : p ∈ pool n ↔ p.Prime ∧ n < p ∧ p ≤ 128*n := by
  rw [pool,mem_sdiff,mem_primes,mem_primes]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,lt_of_not_ge fun g => c ⟨a,g⟩,b⟩
  rintro ⟨a,b,c⟩
  exact ⟨⟨a,c⟩,fun t => (not_le.mpr b) t.2⟩

lemma pool_lower {n : ℕ} (e : 0<n) :
    1/10 ≤ ∑ p ∈ pool n, f p := by
  have a : primes n ⊆ primes (128*n) := by
    intro p h
    obtain ⟨u,v⟩ := mem_primes.mp h
    exact mem_primes.mpr ⟨u,by omega⟩
  rw [pool,sum_sdiff_eq_sub a]
  have v := (prime_sharp e).2
  have w := (prime_sharp (show 1 ≤ 128*n by omega)).1
  have x : (0:ℝ)<n := by positivity
  rw [Nat.cast_mul,Real.log_mul (by positivity) x.ne',
    show ((128:ℕ):ℝ)=2^7 by norm_num,Real.log_pow] at w
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at v
  norm_num at v w
  linarith [log_two]

theorem pool_mass {n : ℕ} (e : 0<n) :
    (n:ℝ) ≤ 10 * (pool n).card * Real.log (128*(n:ℝ)) := by
  have b (p) (h : p ∈ pool n) : f p ≤ Real.log (128*(n:ℝ))/n := by
    obtain ⟨a,c,d⟩ := pool_iff.mp h
    have u := a.one_lt
    have x : 0 < (p:ℝ) := by positivity
    have h : (p:ℝ) ≤ 128*(n:ℝ) := by exact_mod_cast d
    apply (div_le_div_of_nonneg_right (Real.log_le_log x h) x.le).trans
    exact div_le_div_of_nonneg_left (Real.log_nonneg
      ((show (1:ℝ)≤p by exact_mod_cast u.le).trans h)) (by positivity) (by exact_mod_cast c.le)
  have t := (pool_lower e).trans (sum_le_sum b)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by positivity)] at t
  linarith

end
end Heal.Split.Progression

/-! ## BagsF -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section


structure Bags (n : ℕ) where
  set : Site → Finset ℕ
  sub : ∀ j, set j ⊆ pool n
  large : ∀ j, (pool n).card ≤ 14 * (set j).card
  nonempty : ∀ j, (set j).Nonempty
  separate : ∀ i j p, p ∈ set i → p ∈ set j → i=j

lemma bags_exist {n : ℕ} (h : 0<n) : Nonempty (Bags n) := by
  obtain ⟨S,g,b⟩ := choices n h
  have y : S ⊆ pool n := fun p a => pool_iff.mpr (b p a)
  have d : 7 ≤ (pool n).card := g.symm.le.trans (card_le_card y)
  let L := (pool n).card / 7
  have w : Fintype.card (Site × Fin L) ≤ Fintype.card ↥(pool n) := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin]
    unfold L
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le w
  let f := fun i j => (e (i,j)).val
  let T := fun i => univ.image (f i)
  have l (i : Site) : (T i).card=L := by
    unfold T
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    exact fun a b t => congrArg Prod.snd (e.injective (Subtype.ext t))
  refine ⟨⟨T,?_,?_,?_,?_⟩⟩
  · intro i p a
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    exact (e (i,j)).property
  · intro i
    rw [l];unfold L;omega
  · intro i
    rw [← card_pos,l];unfold L;omega
  intro i j p a u
  obtain ⟨x,_,v⟩ := mem_image.mp a
  obtain ⟨z,_,r⟩ := mem_image.mp u
  exact congrArg Prod.fst (e.injective (Subtype.ext (v.trans r.symm)))

end
end Heal.Split.Progression

/-! ## PrimeProb -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section

open Sample

variable {r n k : ℕ}

lemma few_factors (g : 1<r) {x : ℤ} (e : x ≠ 0) (v : x.natAbs ≤ r^k) (S : Finset ℕ)
    (a : ∀ p ∈ S, p.Prime ∧ r≤p ∧ (p:ℤ) ∣ x) : S.card ≤ k := by
  have h := Int.natAbs_pos.mpr e
  have u : S ⊆ x.natAbs.primeFactors := by
    intro p b
    obtain ⟨l,_,t⟩ := a p b
    exact Nat.mem_primeFactors.mpr ⟨l,by simpa using Int.natAbs_dvd_natAbs.mpr t,h.ne'⟩
  have w : (∏ i ∈ S, i) ∣ x.natAbs :=
    by
      apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
      rw [← prod_sdiff u]
      exact dvd_mul_left ..
  apply (Nat.pow_le_pow_iff_right g).mp
  apply le_trans _ ((Nat.le_of_dvd h w).trans v)
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ b => (a _ b).2.1)

lemma hit_bound (g : 1<r) (h : r ≤ n) {x : ℤ} (e : x≠0) (v : x.natAbs ≤ r^k)
    (B : Bags n) (i : Site) :
    avg (fun p : ↥(B.set i) => yes ((p.val:ℤ) ∣ x)) * (n:ℝ) ≤
      140*k*Real.log (128*(n:ℝ)) := by
  let V := (univ : Finset ↥(B.set i)).filter (fun p => (p.val:ℤ) ∣ x)
  have l : V.card ≤ k := by
    rw [← card_image_of_injective V Subtype.val_injective]
    apply few_factors g e v
    intro p u
    obtain ⟨a,b,rfl⟩ := mem_image.mp u
    have y := pool_iff.mp (B.sub _ a.property)
    exact ⟨y.1,h.trans y.2.1.le,(mem_filter.mp b).2⟩
  have t := (B.large i)
  have j : 0<n := (show 0<r by omega).trans_le h
  have b := card_pos.mpr (B.nonempty i)
  have z := pool_mass j
  have w : 0 ≤ Real.log (128*(n:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1≤128*n by omega))
  have d := z.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show ((pool n).card:ℝ) ≤ 14*(B.set i).card by exact_mod_cast t)
      (show (0:ℝ)≤10 by norm_num)) w)
  rw [avg_yes,Fintype.card_coe,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul (Nat.cast_le.mpr l) d (by positivity) (by positivity)).trans_eq (by ring)

end
end Heal.Split.Progression

/-! ## RangesF -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section

open Sample

variable {r m : ℕ}

def limit (r m : ℕ) (j : Site) := 180*scale r j m

lemma power_range (a : 23040 ≤ r) (b : 0<m) (e : m≤r) (j : Site) :
    r ≤ limit r m j ∧ 128*limit r m j ≤ r^7 := by
  have g : 0 < r := by omega
  have u := Nat.le_mul_of_pos_right r b
  have t : r*m ≤ r^2 := (Nat.mul_le_mul_left _ e).trans_eq (pow_two _).symm
  have v : (r*m)^2 ≤ scale r j m := by
    have h : 0 < height r j m := by unfold height;split <;> positivity
    exact Nat.le_mul_of_pos_left _ h
  have y : scale r j m ≤ (r*m)^3 := by
    unfold scale height
    rw [show (r*m)^3=(r*m)*(r*m)^2 by ring]
    split
    · exact Nat.mul_le_mul_right _ (Nat.mul_pos g b)
    exact le_rfl
  constructor
  · exact (u.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
      (v.trans (Nat.le_mul_of_pos_left _ (by decide : 0<180)))
  rw [limit,← mul_assoc]
  exact (Nat.mul_le_mul a (y.trans (Nat.pow_le_pow_left t _))).trans_eq (by ring)

lemma overlap (a : 23040 ≤ r) (b : 0<m) {j k : Site} (w : limit r m j ≤ 128*limit r m k) :
    limit r m j ≤ limit r m k := by
  have g : 128<r*m := lt_of_lt_of_le (by omega : 128<r) (Nat.le_mul_of_pos_right _ b)
  have p : 0<r*m := by omega
  have h : 128 * (180 * (1 * (r*m)^2)) < 180 * (r*m*(r*m)^2) := by
    calc
      _ = 180 * (128*(r*m)^2) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right g (pow_pos p _)) (by decide)
  unfold limit scale height at w ⊢
  split_ifs at * <;> first | exact le_rfl | exact (not_le.mpr h w).elim |
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)

def bags (n : ℕ) (p : 0<n) := Classical.choice (bags_exist p)
def menu (r m : ℕ) (j : Site) :=
  if h : 0 < limit r m j then (bags _ h).set j else ∅

lemma menu_eq (a : 23040≤r) (b : 0<m) (e : m≤r) (j : Site) :
    ∃ h : 0<limit r m j, menu r m j = (bags _ h).set j := by
  have h := (show 0<r by omega).trans_le (power_range a b e j).1
  exact ⟨h,dif_pos h⟩

lemma disjoint_menu (a : 23040≤r) (b : 0<m) (e : m≤r) {j k : Site} {p : ℕ}
    (u : p ∈ menu r m j) (v : p ∈ menu r m k) : j=k := by
  obtain ⟨h,l⟩ := menu_eq a b e j
  obtain ⟨g,y⟩ := menu_eq a b e k
  rw [l] at u
  rw [y] at v
  have q := pool_iff.mp ((bags _ h).sub j u)
  have z := pool_iff.mp ((bags _ g).sub k v)
  have d := le_antisymm (overlap a b (q.2.1.le.trans z.2.2)) (overlap a b (z.2.1.le.trans q.2.2))
  have t (x y : ℕ) (a : 0<x) (b : 0<y) (w : x=y) (i : Site) :
      (bags x a).set i = (bags y b).set i := by subst x;rfl
  rw [t _ _ h g d] at u
  exact (bags _ g).separate _ _ p u v

end
end Heal.Split.Progression

/-! ## SevenF -/

namespace Heal.Split.Progression
open Finset
open scoped Classical
noncomputable section

open Sample
variable {r m : ℕ}

lemma menu_populated (a : 23040≤r) (b : 0<m) (e : m≤r) (j : Site) :
    (menu r m j).Nonempty := by
  obtain ⟨h,t⟩ := menu_eq a b e j
  rw [t]
  exact (bags _ h).nonempty j

lemma menu_entry (a : 23040≤r) (b : 0<m) (e : m≤r) {j : Site} {p : ℕ}
    (u : p ∈ menu r m j) : p.Prime ∧ limit r m j < p ∧ p ≤ 128 * limit r m j := by
  obtain ⟨h,t⟩ := menu_eq a b e j
  rw [t] at u
  exact pool_iff.mp ((bags _ h).sub j u)

theorem equation7 (a : 23040≤r) (b : 0<m) (e : m≤r) {k : ℕ}
    {x : ℤ} (u : x≠0) (v : x.natAbs ≤ r^k) (j : Site) :
    avg (fun p : ↥(menu r m j) => yes ((p.val:ℤ) ∣ x)) * (scale r j m:ℝ) ≤
      6*k*Real.log r := by
  obtain ⟨h,t⟩ := menu_eq a b e j
  obtain ⟨l,z⟩ := power_range a b e j
  rw [t]
  have y := hit_bound (show 1<r by omega) l u v (bags _ h) j
  have w : Real.log (128*(limit r m j:ℝ)) ≤ Real.log ((r:ℝ)^7) :=
    Real.log_le_log (by positivity) (by exact_mod_cast z)
  rw [Real.log_pow] at w
  have g := y.trans (mul_le_mul_of_nonneg_left w (by positivity))
  rw [show (limit r m j:ℝ)=180*(scale r j m:ℝ) by unfold limit;push_cast;rfl] at g
  norm_num at g
  have p := Real.log_nonneg (show (1:ℝ)≤r by exact_mod_cast (show 1≤r by omega))
  linarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ _) p]

abbrev Tuple (r m : ℕ) := (j : Site) → ↥(menu r m j)

theorem tuple_exists (a : 23040≤r) (b : 0<m) (e : m≤r) : Nonempty (Tuple r m) := by
  choose p t using fun j => menu_populated a b e j
  exact ⟨fun j => ⟨p j,t j⟩⟩

def params (a : 23040≤r) (b : 0<m) (e : m≤r) (z : Tuple r m) : Params r where
  m := fun _ => m
  P := fun j => (z j).val
  pos := fun _ => b
  prime := fun j => (menu_entry a b e (z j).property).1
  inj := by
    intro j l t
    change (z j).val=(z l).val at t
    exact disjoint_menu a b e (z j).property (t.symm ▸ (z l).property)
  large := by omega
  bigger := fun j => (power_range a b e j).1.trans_lt (menu_entry a b e (z j).property).2.1
  lower := fun j => (menu_entry a b e (z j).property).2.1

theorem params_uniform (a : 23040≤r) (b : 0<m) (e : m≤r) (h : r^16≤m^17) (z : Tuple r m) :
    Uniform (params a b e z) m := by
  refine ⟨fun _ => rfl,e,h,?_⟩
  intro j
  exact (menu_entry a b e (z j).property).2.2.trans_eq (by rw [limit,← mul_assoc];rfl)

end
end Heal.Split.Progression

/-! ## KernelSize -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


section
variable {K : Type} [Field K] {X : Frame K} {n m : Col K}

lemma rel (t : mult X n = ⟨0,0,0⟩) (q : Col K) :
    dot q (X 0)*n.a + dot q (X 1)*n.u + dot q (X 2)*n.v = 0 := by
  have l := congrArg (dot q) t
  simp only [mult,dot] at *
  linear_combination l

lemma one_coord (g : X 0 ≠ ⟨0,0,0⟩)
    (u : mult X n = ⟨0,0,0⟩) (v : mult X m = ⟨0,0,0⟩)
    (a : n.u = m.u) (b : n.v = m.v) : n=m := by
  obtain ⟨y,h⟩ := first_pair g
  obtain ⟨z,t⟩ := finish_pair h
  obtain ⟨q,e,_⟩ := interpolate (by rw [t];exact one_ne_zero :
    det ![X 0,y,z] ≠ 0) 1 0 0
  have w := rel u q
  have f := rel v q
  rw [a,b,e,one_mul] at w
  rw [e,one_mul] at f
  exact col_ext (by linear_combination w-f) a b

lemma two_coord {x y z : Col K} (g : ¬ parallel x y)
    {a b c d e : K}
    (h : ∀ q : Col K, dot q x*a + dot q y*b + dot q z*e = 0)
    (k : ∀ q : Col K, dot q x*c + dot q y*d + dot q z*e = 0) :
    a=c ∧ b=d := by
  obtain ⟨w,t⟩ := finish_pair g
  have i : det ![x,y,w] ≠ 0 := by rw [t];exact one_ne_zero
  obtain ⟨p,l,m,_⟩ := interpolate i 1 0 0
  obtain ⟨q,u,v,_⟩ := interpolate i 0 1 0
  have r := h p
  have s := k p
  have f := h q
  have g := k q
  rw [l,m] at r s
  rw [u,v] at f g
  constructor
  · linear_combination r-s
  linear_combination f-g

lemma code_pair (h : ¬(parallel (X 0) (X 1) ∧ parallel (X 0) (X 2))) :
    ∃ f : Col K → K, ∀ n m, mult X n = ⟨0,0,0⟩ → mult X m = ⟨0,0,0⟩ →
      f n = f m → n=m := by
  by_cases g : parallel (X 0) (X 1)
  · have k : ¬ parallel (X 0) (X 2) := fun a => h ⟨g,a⟩
    refine ⟨Col.u,?_⟩
    intro n m u v b
    have i (q : Col K) : dot q (X 0)*n.a + dot q (X 2)*n.v + dot q (X 1)*m.u = 0 := by
      rw [add_right_comm,← b];exact rel u q
    have j (q : Col K) : dot q (X 0)*m.a + dot q (X 2)*m.v + dot q (X 1)*m.u = 0 := by
      rw [add_right_comm];exact rel v q
    obtain ⟨a,c⟩ := two_coord k i j
    exact col_ext a b c
  refine ⟨Col.v,?_⟩
  intro n m u v b
  have y (q : Col K) := rel u q
  have l (q : Col K) := rel v q
  obtain ⟨a,c⟩ := two_coord g y (fun q => by rw [b];exact l q)
  exact col_ext a c b

end

def space (p : ℕ) [NeZero p] (X : Mat) :=
  univ.filter (fun n => mult (modFrame p X) n = ⟨0,0,0⟩)

lemma local_size {p : ℕ} [hp : Fact p.Prime] (X : Mat) (g : cast p (X 0) ≠ ⟨0,0,0⟩) :
    (space p X).card ≤ rankWeight p X * p := by
  let Y := fun i => cast p (X i)
  have w (n : ↥(space p X)) : mult Y n.val = ⟨0,0,0⟩ := (mem_filter.mp n.property).2
  rw [← Fintype.card_coe]
  unfold rankWeight
  by_cases t : OneRank Y
  · rw [if_pos t]
    let f : ↥(space p X) → ZMod p × ZMod p := fun n => (n.val.u,n.val.v)
    have l : Function.Injective f := fun i j h =>
      Subtype.ext (one_coord g (w i) (w j) (congrArg Prod.fst h) (congrArg Prod.snd h))
    exact (Fintype.card_le_of_injective f l).trans_eq (by rw [Fintype.card_prod,ZMod.card])
  rw [if_neg t,one_mul]
  obtain ⟨f,l⟩ := code_pair (X:=Y) t
  exact (Fintype.card_le_of_injective (fun n : ↥(space p X) => f n.val)
    (fun i j h => Subtype.ext (l _ _ (w i) (w j) h))).trans_eq (ZMod.card _)

end
end Heal.Split.Large

/-! ## WideBox -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


def slice (R h : ℕ) (x : ℤ) := (x+R).toNat / h

lemma slice_inj {R h : ℕ} (p : 0<h) {x y : ℤ} (a : x.natAbs ≤ R) (b : y.natAbs ≤ R)
    (l : slice R h x = slice R h y) (g : (x:ZMod h)=y) : x=y := by
  have v : (h:ℤ) ∣ (((x+R).toNat:ℤ) - (y+R).toNat) := by
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),add_sub_add_right_eq_sub]
    have t := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp g.symm
    exact t
  have c := DivMean.separated (i:=(x+R).toNat) (j:=(y+R).toNat) p v l
  omega

def chunk (R h : ℕ) (x : V) : V := ⟨slice R h x.a,slice R h x.u,slice R h x.v⟩

lemma chunk_mem {R h : ℕ} {x : V} (a : ht x ≤ R) :
    chunk R h x ∈ box (2*R/h) := by
  have w (y : ℤ) (t : y.natAbs ≤ R) : slice R h y ≤ 2*R/h :=
    Nat.div_le_div_right (show (y+R).toNat ≤ 2*R by omega)
  obtain ⟨u,v,g⟩ := ht_le.mp a
  rw [mem_box,ht_le]
  simpa only [chunk,Int.natAbs_natCast] using And.intro (w _ u) (And.intro (w _ v) (w _ g))

lemma chunk_inj {R h : ℕ} (p : 0<h) {x y : V} (a : ht x ≤ R) (b : ht y ≤ R)
    (l : chunk R h x = chunk R h y) (g : cast h x=cast h y) : x=y := by
  simp only [chunk,Col.mk.injEq,Int.ofNat_inj] at l
  have u := ht_le.mp a
  have v := ht_le.mp b
  exact col_ext (slice_inj p u.1 v.1 l.1 (congrArg Col.a g))
    (slice_inj p u.2.1 v.2.1 l.2.1 (congrArg Col.u g))
    (slice_inj p u.2.2 v.2.2 l.2.2 (congrArg Col.v g))

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)

lemma combine_cast {x y : V} (u : ∀ j, cast (place s j) x=cast (place s j) y) :
    cast s.h x=cast s.h y := by
  have w (k : V → ℤ) (e : ∀ j, (k x : ZMod (place s j))=k y) :
      (k x : ZMod s.h)=k y := by
    simp only [ZMod.intCast_eq_intCast_iff_dvd_sub] at e ⊢
    exact s.hdvd.mpr ⟨e none,fun j => e (some j)⟩
  exact col_ext (w Col.a (fun j => congrArg Col.a (u j)))
    (w Col.u (fun j => congrArg Col.u (u j))) (w Col.v (fun j => congrArg Col.v (u j)))

def fits (X : Mat) (n : V) := mult (modFrame s.h X) (cast s.h n) = ⟨0,0,0⟩

lemma local_mem {X : Mat} {n : V} (e : fits s X n) (j : Place) :
    cast (place s j) n ∈ space (place s j) X := by
  unfold fits modFrame at e
  rw [← shift_cast] at e
  have l : cast s.h (mult X n) = cast s.h Count.zero := e.trans (by simp [cast,Count.zero])
  have z := descend (place_dvd s j) l
  rw [shift_cast] at z
  exact mem_filter.mpr ⟨mem_univ _,z.trans (by simp [cast,Count.zero])⟩

end
end Heal.Split.Large

/-! ## WideCount -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) {X : Mat}
abbrev Crt (s : Params r) (X : Mat) := (j : Place) → ↥(space (place s j) X)

lemma classes (z : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩) :
    Fintype.card (Crt s X) ≤ s.D₂ X * s.h := by
  have g := prod_le_prod' (s:=univ) (fun j _ => local_size X (z j))
  rw [prod_mul_distrib,← D₂_prod,place_prod] at g
  simpa only [Crt,Fintype.card_pi,Fintype.card_coe] using g

theorem any_cube (z : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩)
    {R : ℕ} {T : Finset V} (a : ∀ n ∈ T, ht n ≤ R) (b : ∀ n ∈ T, fits s X n) :
    T.card ≤ (2*(2*R/s.h)+1)^3 * (s.D₂ X * s.h) := by
  let H := 2*R/s.h
  let f : ↥T → ↥(box H) × Crt s X := fun x =>
    (⟨chunk R s.h x.val,chunk_mem (a _ x.property)⟩,fun j => ⟨_,local_mem s (b _ x.property) j⟩)
  have u : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply chunk_inj (Nat.mul_pos hr.out.pos s.Lpos) (a _ x.property) (a _ y.property)
    · exact congrArg (fun k => k.1.val) h
    exact combine_cast s (fun j => congrArg (fun k => (k.2 j).val) h)
  have t := Fintype.card_le_of_injective f u
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at t
  exact t.trans (Nat.mul_le_mul (card_box H) (classes s z))

theorem wide_count (z : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩)
    {R : ℕ} {T : Finset V} (g : s.h ≤ 4*R) (a : ∀ n ∈ T, ht n ≤ R) (b : ∀ n ∈ T, fits s X n) :
    T.card*s.h^2 ≤ 512*R^3*s.D₂ X := by
  have w : (2*(2*R/s.h)+1)*s.h ≤ 8*R := by
    rw [add_mul,one_mul,mul_assoc]
    have := Nat.div_mul_le_self (2*R) s.h
    omega
  calc
    _ ≤ ((2*(2*R/s.h)+1)^3 * (s.D₂ X * s.h))*s.h^2 :=
      Nat.mul_le_mul_right _ (any_cube s z a b)
    _ = ((2*(2*R/s.h)+1)*s.h)^3*s.D₂ X := by ring
    _ ≤ (8*R)^3*s.D₂ X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w _)
    _ = _ := by ring

end
end Heal.Split.Large

/-! ## BandsF -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) {X : Mat}

def factorH (s : Params r) (n : V) := (s.h:ℝ)^2 / (ht n:ℝ)^3

lemma band (z : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩)
    {R : ℕ} {T : Finset V} (p : 0 < R) (b : ∀ n ∈ T, fits s X n)
    (a : ∀ n ∈ T, ht n ≤ R) (g : ∀ n ∈ T, s.h ≤ 4*ht n) (l : ∀ n ∈ T, R/2 < ht n) :
    ∑ n ∈ T, factorH s n ≤ 4096 * s.D₂ X := by
  rcases eq_empty_or_nonempty T with rfl|⟨u,t⟩
  · rw [sum_empty];positivity
  have v : (T.card:ℝ)*(s.h:ℝ)^2 ≤ 512*(R:ℝ)^3*s.D₂ X := by
    exact_mod_cast wide_count s z ((g u t).trans (Nat.mul_le_mul_left _ (a u t))) a b
  have h (n : V) (w : n ∈ T) : factorH s n ≤ (s.h:ℝ)^2 / ((R:ℝ)/2)^3 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    have y := l n w
    exact_mod_cast (show R ≤ ht n*2 by omega)
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact v.trans_eq (by ring)

lemma log_halve {R : ℕ} (e : 0 < R/2) :
    Real.log (R/2:ℕ) + 1/2 ≤ Real.log R := by
  have t : 0 < ((R/2:ℕ):ℝ) := by positivity
  have a := Real.log_le_log (show 0 < ((R/2:ℕ):ℝ)*2 by positivity)
    (by exact_mod_cast Nat.div_mul_le_self R 2 : ((R/2:ℕ):ℝ)*2 ≤ R)
  rw [Real.log_mul t.ne' (by norm_num)] at a
  linarith [Progression.log_two]

def annulus (s : Params r) (X : Mat) (R : ℕ) :=
  (box R).filter (fun n => fits s X n ∧ s.h ≤ 4*ht n)

theorem wide_sum (z : ∀ j, cast (place s j) (X 0) ≠ ⟨0,0,0⟩) (R : ℕ) :
    ∑ n ∈ annulus s X R, factorH s n ≤ 8192 * s.D₂ X * (1+Real.log R) := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    have j := Nat.mul_pos hr.out.pos s.Lpos
    have b (n) (h : n ∈ annulus s X R) : ht n ≤ R := mem_box.mp (mem_filter.mp h).1
    have t (n) (h : n ∈ annulus s X R) := (mem_filter.mp h).2
    have p : ∀ n ∈ annulus s X R, 0 < ht n := fun n h => by
      have u : s.h ≤ 4*ht n := (t n h).2
      have w : 0<s.h := j
      omega
    have g : 0 ≤ Real.log R := by
      by_cases e : R=0
      · simp [e]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
    rcases eq_empty_or_nonempty (annulus s X R) with e|⟨u,l⟩
    · rw [e,sum_empty];positivity
    have a := (p u l).trans_le (b u l)
    let T := (annulus s X R).filter (fun n => ¬ht n ≤ R/2)
    have y := band (T:=T) s z a (fun n h => (t n (mem_filter.mp h).1).1)
      (fun n h => b n (mem_filter.mp h).1) (fun n h => (t n (mem_filter.mp h).1).2)
      (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
    have d : (annulus s X R).filter (fun n => ht n ≤ R/2) = annulus s X (R/2) := by
      ext n
      simp only [annulus,mem_filter,mem_box]
      exact ⟨fun w => ⟨w.2,w.1.2⟩,fun w => ⟨⟨w.1.trans (Nat.div_le_self ..),w.2⟩,w.1⟩⟩
    by_cases k : 0 < R/2
    · rw [← sum_filter_add_sum_filter_not (annulus s X R) (fun n => ht n ≤ R/2),d]
      apply (add_le_add (ih _ (by omega : R/2 < R)) y).trans
      linarith [mul_le_mul_of_nonneg_left (log_halve k) (Nat.cast_nonneg (s.D₂ X) : (0:ℝ) ≤ _)]
    have w : T = annulus s X R := filter_true_of_mem fun n h => by have := p n h;omega
    rw [← w]
    exact y.trans (by nlinarith [(Nat.cast_nonneg (s.D₂ X) : (0:ℝ) ≤ _)])

end
end Heal.Split.Large

/-! ## MaxNorm -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)
lemma side_bound : D.N ≤ r^71 := by
  have v : D.N^3 ≤ r^156*D.s.F^3*width r^4 := Project.cube_bound .. 
  have b := D.u.le
  have g := hr.out.pos
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (Nat.zero_le _)
  rw [D.u.volume] at v
  apply v.trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left b 17) 3)) (Nat.pow_le_pow_left b 4)).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right g (by decide)

lemma log_radius : 1+Real.log ((8*D.N^2:ℕ):ℝ) ≤ 144*Real.log r := by
  have a : 8 ≤ r := by have := D.s.large;omega
  have e : 0 < D.N := by have x : 2≤D.N := (box_lower D.u).2;omega
  have l : 8*D.N^2 ≤ r^143 := (Nat.mul_le_mul a
    (Nat.pow_le_pow_left (side_bound D) 2)).trans_eq (by ring)
  have t := Real.log_le_log (show (0:ℝ)< ((8*D.N^2:ℕ):ℝ) by positivity)
    (by exact_mod_cast l : ((8*D.N^2:ℕ):ℝ)≤(r:ℝ)^143)
  have b := Real.log_le_log (show (0:ℝ)<2^3 by norm_num)
    (by exact_mod_cast a : (2:ℝ)^3≤r)
  rw [Real.log_pow] at t b
  norm_num at t b ⊢
  linarith [Progression.log_two]

def normals (x : D.Sources) := annulus D.s (D.source x) (8*D.N^2)

lemma sources_good (x : D.Sources) (j : Place) : cast (place D.s j) (D.source x 0) ≠ ⟨0,0,0⟩ :=
  good_source D.s D.t (D.s.realizes D.t (D.inputs x) (D.noise x))
    (D.coords_nz x).1 (D.coords_nz x).2 j

theorem normals_sum (x : D.Sources) :
    ∑ n ∈ normals D x, factorH D.s n ≤ 8192 * D.s.D₂ (D.source x) * (144*Real.log r) :=
  (wide_sum D.s (sources_good D x) _).trans (mul_le_mul_of_nonneg_left (log_radius D) (by positivity))

end
end Heal.Split.Large

/-! ## Modes -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)
abbrev Mode := Option (Fin 3 × Fin 3)

def index (m : Mode) := match m with
  | none => 1
  | some _ => D.q

def checkMode (n : V) (Y : Mat) (m : Mode) := match m with
  | none => Function.Injective (modFrame D.q Y)
  | some (i,j) => i ≠ j ∧ Transverse D.q (delta i j) n ∧ cast D.q (Y i) = cast D.q (Y j)

def sliceSet (x : D.Sources) (n : V) (m : Mode) :=
  (D.dead x).filter fun Y => Prim n ∧ kills n Y ∧ checkMode D n Y m

lemma index_pos (m : Mode) : 0 < index D m := by
  cases m
  · exact Nat.zero_lt_one
  exact D.prime.pos

lemma base_box {x : D.Sources} {Y : Mat} (h : Y ∈ D.dead x) :
    inBox D.N Y ∧ Function.Injective Y ∧ modFrame D.s.h Y ∈ D.images x ∧ det Y=0 := by
  obtain ⟨a,b,c⟩ := mem_filter.mp h
  have v := D.narrow a
  exact ⟨v.1,v.2.1,b.2,c⟩

lemma slice_count (x : D.Sources) (n : V) (m : Mode) :
    (sliceSet D x n m).card*D.s.h^6*(index D m*ht n)^3 ≤
      4^8*(72*D.N^2)^3*(D.images x).card := by
  rcases eq_empty_or_nonempty (sliceSet D x n m) with e|⟨Y,v⟩
  · simp [e]
  have q (Z) (h : Z ∈ sliceSet D x n m) := base_box D (mem_filter.mp h).1
  have p := (mem_filter.mp v).2.1
  have b (Z) (h : Z ∈ sliceSet D x n m) := (q Z h).1
  have a (Z) (h : Z ∈ sliceSet D x n m) := (q Z h).2.1
  have e (Z) (h : Z ∈ sliceSet D x n m) := (q Z h).2.2.1
  have z (Z) (h : Z ∈ sliceSet D x n m) := (q Z h).2.2.2
  have k (Z) (h : Z ∈ sliceSet D x n m) := (mem_filter.mp h).2.2.1
  rcases m with _|⟨i,j⟩
  · exact equation22_count D.s (sources_good D x) p (Nat.coprime_one_left _)
      (w:=Count.zero) (Or.inl rfl) b a e z k (fun _ _ _ => one_dvd _)
  have h : Transverse D.q (delta i j) n := (mem_filter.mp v).2.2.2.2.1
  exact equal_count D.s (sources_good D x) p D.coprime h b a e z k
    (fun _ t => (mem_filter.mp t).2.2.2.2.2)

lemma colors_small : colors (width r)^2 ≤ D.q := by
  have g := D.s.large
  have w : 800^2 ≤ r^30 := (show 800^2 ≤ 30^30 by decide).trans (Nat.pow_le_pow_left g.le 30)
  rw [colors,mul_pow,← pow_mul]
  exact (Nat.mul_le_mul w (Nat.pow_le_pow_left D.u.le _)).trans
    ((show r^30*r^(2*2) = r^34 by ring).le.trans D.lower.le)

lemma slice_price {x : D.Sources} {n : V} {m : Mode} {Y : Mat} (h : Y ∈ sliceSet D x n m) :
    D.aux Y * D.test x Y ≤ 4 * (index D m:ℝ)^3 := by
  letI : NeZero (width r) := ⟨D.u.pos.ne'⟩
  have a := (base_box D (mem_filter.mp h).1).1
  have w : 0 ≤ D.aux Y := mul_nonneg (by positivity) (prob_nn _)
  have g := equation14 (m:=width r) (keys D.S x D.q Y) (spacing D.N D.s.h D.q)
    (w:=tests D.S x (width r) D.N Y) (fun i => small_vec D.u (a i) _)
  cases m with
  | none =>
    have d : Function.Injective (modFrame D.q Y) := (mem_filter.mp h).2.2.2
    have t : D.test x Y ≤ 1 := g.1 (fun _ _ l => d (congrArg Prod.snd l))
    apply (mul_le_of_le_one_right w t).trans
    simpa only [index,Nat.cast_one,one_pow,mul_one] using W_distinct D.nonsq d
  | some l =>
    have u : D.test x Y ≤ (D.q:ℝ) := g.2.2.trans (by exact_mod_cast colors_small D)
    have b : D.aux Y ≤ (D.q:ℝ)^2 := W_any _ _
    apply ((mul_le_mul_of_nonneg_left u w).trans (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg D.q))).trans
    change (D.q:ℝ)^2 * D.q ≤ 4 * (D.q:ℝ)^3
    rw [← pow_succ]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

end
end Heal.Split.Large

/-! ## ModeCost -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def bound : ℝ := 4^9*72^3
lemma bound_pos : 0 < bound := by unfold bound;positivity

lemma charge_nn (x : D.Sources) (Y : Mat) : 0 ≤ D.charge x Y := by
  have w : 0 ≤ D.aux Y := mul_nonneg (by positivity) (prob_nn _)
  have t : 0 ≤ D.test x Y := mul_nonneg (by positivity) (prob_nn _)
  unfold Scheme.charge
  split
  · exact div_nonneg (mul_nonneg w t) (by positivity)
  exact le_rfl

def paid (x : D.Sources) (Y : Mat) := D.charge x Y * (D.s.h:ℝ)^8

lemma paid_nn (x : D.Sources) (Y : Mat) : 0 ≤ paid D x Y :=
  mul_nonneg (charge_nn D x Y) (by positivity)

lemma mode_arith {Z h d n N O : ℕ} (_p : 0<d) (l : 0<n) (v : 0<O)
    (q : Z*h^6*(d*n)^3 ≤ 4^8*(72*N^2)^3*O) :
    (Z:ℝ) * (4*(d:ℝ)^3/(O:ℝ)*(h:ℝ)^8) ≤
      bound*(N:ℝ)^6*((h:ℝ)^2/(n:ℝ)^3) := by
  have t : (Z:ℝ)*h^6*((d:ℝ)*n)^3 ≤ 4^8*(72*(N:ℝ)^2)^3*(O:ℝ) := by exact_mod_cast q
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (O:ℝ)*(n:ℝ)^3 by positivity)
  unfold bound
  calc
    _ = (4*(h:ℝ)^2)*(Z*h^6*((d:ℝ)*n)^3) := by field_simp;ring
    _ ≤ (4*(h:ℝ)^2)*(4^8*(72*(N:ℝ)^2)^3*O) := mul_le_mul_of_nonneg_left t (by positivity)
    _ = _ := by field_simp;ring

set_option maxHeartbeats 750000 in
lemma mode_total (x : D.Sources) (n : V) (m : Mode) :
    ∑ Y ∈ sliceSet D x n m, paid D x Y ≤ bound*(D.N:ℝ)^6*factorH D.s n := by
  have l := bound_pos
  rcases eq_empty_or_nonempty (sliceSet D x n m) with e|⟨A,a⟩
  · rw [e,sum_empty];unfold factorH;positivity
  have p := ht_pos.mpr (Count.nonzero (mem_filter.mp a).2.1)
  have z : 0<(D.images x).card := orbit_pos _
  have y (Y) (g : Y ∈ sliceSet D x n m) : paid D x Y ≤
      4*(index D m:ℝ)^3/(D.images x).card*(D.s.h:ℝ)^8 := by
    have b := (mem_filter.mp (mem_filter.mp g).1).2.1
    rw [paid,Scheme.charge,if_pos b]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (slice_price D g)
      (Nat.cast_nonneg (D.images x).card)) (by positivity : 0≤(D.s.h:ℝ)^8)
  apply (sum_le_sum y).trans
  rw [sum_const,nsmul_eq_mul]
  exact mode_arith (index_pos D m) p z (slice_count D x n m)

end
end Heal.Split.Large

/-! ## RegularF -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma union_cost {α β : Type} [DecidableEq β] {T : Finset α} {A : α → Finset β}
    {w : β → ℝ} (h : ∀ z, 0 ≤ w z) :
    ∑ z ∈ T.biUnion A, w z ≤ ∑ i ∈ T, ∑ z ∈ A i, w z := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i t f ih =>
    rw [biUnion_insert,sum_insert f]
    apply le_trans _ (add_le_add_left ih _)
    have b : 0 ≤ ∑ z ∈ A i ∩ t.biUnion A, w z := sum_nonneg (fun z _ => h z)
    exact (le_add_of_nonneg_right b).trans_eq (sum_union_inter ..)

def ordinary (x : D.Sources) (n : V) :=
  univ.biUnion (sliceSet D x n)

def covered (x : D.Sources) := (normals D x).biUnion (ordinary D x)

def rest (x : D.Sources) := D.dead x \ covered D x

lemma mode_sum (x : D.Sources) (n : V) :
    (∑ Y ∈ ordinary D x n, paid D x Y) ≤ 10*(bound*(D.N:ℝ)^6)*factorH D.s n := by
  apply le_trans (b:=∑ m : Mode, ∑ Y ∈ sliceSet D x n m, paid D x Y)
  · exact union_cost (paid_nn D x)
  have y := sum_le_sum (s:=univ) (fun m _ => mode_total D x n m)
  have q : Fintype.card Mode = 10 := by simp [Mode]
  rw [sum_const,card_univ,q,nsmul_eq_mul,Nat.cast_ofNat,← mul_assoc] at y
  exact y

def countConstant : ℝ := 10*bound*8192*144

lemma covered_weight (x : D.Sources) :
    ∑ Y ∈ covered D x, paid D x Y ≤
      countConstant*(D.N:ℝ)^6*(rankCost D x*Real.log r) := by
  have u := bound_pos
  have p : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr.out.pos)
  rcases eq_empty_or_nonempty (covered D x) with e|⟨Y,v⟩
  · rw [e,sum_empty]
    unfold countConstant rankCost
    split <;> positivity
  obtain ⟨n,_,a⟩ := mem_biUnion.mp v
  obtain ⟨m,_,w⟩ := mem_biUnion.mp a
  obtain ⟨b,t,g⟩ := mem_filter.mp (mem_filter.mp w).1
  obtain ⟨j,z⟩ := D.compatible b t
  rw [rankCost,if_pos (show D.filtered x ∧ D.chosenDet x = 0 from ⟨z,j.symm.trans g⟩)]
  apply le_trans (b:=∑ k ∈ normals D x, ∑ A ∈ ordinary D x k, paid D x A)
  · exact union_cost (paid_nn D x)
  apply (sum_le_sum (fun k _ => mode_sum D x k)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (normals_sum D x) (by positivity :
    0 ≤ 10*(bound*(D.N:ℝ)^6))).trans_eq (by unfold countConstant;ring)

def paidTotal := ∑ x, ∑ Y ∈ covered D x, paid D x Y
def uncovered := ∑ x, ∑ Y ∈ rest D x, paid D x Y
def fullConstant := countConstant * rankConstant

lemma covered_total : (r:ℝ)^2*paidTotal D ≤ fullConstant*(D.N:ℝ)^6*D.size := by
  have p := bound_pos
  have a : 0 ≤ countConstant := by unfold countConstant;positivity
  have u := sum_le_sum (s:=univ) (fun x _ => covered_weight D x)
  rw [← mul_sum,← sum_mul] at u
  apply (mul_le_mul_of_nonneg_left u (sq_nonneg (r:ℝ))).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (singular_rank D)
    (by positivity : 0≤countConstant*(D.N:ℝ)^6)).trans_eq (by unfold fullConstant;ring)

lemma decompose :
    (∑ x, D.secondPart x)*(D.s.h:ℝ)^8 = paidTotal D + uncovered D := by
  rw [sum_mul,paidTotal,uncovered,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have l : covered D x ⊆ D.dead x := by
    intro Y h
    obtain ⟨n,_,k⟩ := mem_biUnion.mp h
    obtain ⟨m,_,e⟩ := mem_biUnion.mp k
    exact (mem_filter.mp e).1
  rw [Scheme.secondPart,sum_mul,rest,add_comm,sum_sdiff l]
  rfl

end
end Heal.Split.Large

/-! ## LeftF -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def short (n : V) := 4*ht n < D.s.h

def exception (n : V) (Y : Mat) :=
  (∃ i j, cast D.q (Y i) ≠ cast D.q (Y j)) ∧
  ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    cast D.q (Y i) = cast D.q (Y j) ∧ ¬ Transverse D.q (delta i j) n ∧
    (D.q:ℤ) ∣ n.a+n.u+n.v ∧ (D.q:ℤ) ∣ coords n k ∧ D.q ≤ ht n

lemma no_mode {n : V} {Y : Mat} (p : Prim n)
    (u : n.a ≠ 0 ∧ n.u ≠ 0 ∧ n.v ≠ 0) (w : ∀ m, ¬ checkMode D n Y m) :
    exception D n Y := by
  have a : ∃ i j, cast D.q (Y i) ≠ cast D.q (Y j) := by
    by_contra! e
    rcases three_same (q:=D.q) p with l|l
    · exact w (some (0,1)) ⟨by decide,l,e 0 1⟩
    exact w (some (0,2)) ⟨by decide,l,e 0 2⟩
  have b : ¬ Function.Injective (modFrame D.q Y) := w none
  unfold Function.Injective at b
  push_neg at b
  obtain ⟨i,j,c,d⟩ := b
  have e : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    by_cases t : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,t⟩
    by_cases l : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,l⟩
    exact ⟨2,by omega⟩
  obtain ⟨k,r,s⟩ := e
  have t : ¬ Transverse D.q (delta i j) n := fun l => w (some (i,j)) ⟨d,l,c⟩
  exact ⟨a,i,j,k,d,r,s,c,t,exceptional_large d r s t u⟩

theorem rest_cases {x : D.Sources} {Y : Mat} (h : Y ∈ rest D x) :
    Y ∈ D.dead x ∧ ∃ n : V, Prim n ∧ kills n Y ∧ ht n ≤ 8*D.N^2 ∧
      (n.a ≠ 0 ∧ n.u ≠ 0 ∧ n.v ≠ 0) ∧ fits D.s (D.source x) n ∧
      (short D n ∨ exception D n Y) := by
  obtain ⟨u,w⟩ := mem_sdiff.mp h
  obtain ⟨b,l,e,z⟩ := base_box D u
  obtain ⟨_,n,p,k,t,q,a,_⟩ := equation21 D.s b l z e
  refine ⟨u,n,p,k,t,q,a,?_⟩
  by_cases g : 4*ht n < D.s.h
  · exact Or.inl g
  right
  apply no_mode D p q
  intro m j
  exact w (mem_biUnion.mpr ⟨n,mem_filter.mpr ⟨mem_box.mpr t,a,le_of_not_gt g⟩,
    mem_biUnion.mpr ⟨m,mem_univ _,mem_filter.mpr ⟨u,p,k,j⟩⟩⟩)

def ShortOrExceptional := ∃ C : ℝ, 0<C ∧ ∃ r₀ : ℕ,
  ∀ r : ℕ, r₀ ≤ r → ∀ h : Fact r.Prime, r%3 = 1 →
    ∃ D : @Scheme r h, (r:ℝ)^2 * uncovered D ≤ C*(D.N:ℝ)^6*D.size

theorem from_rest (t : ShortOrExceptional) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Select.Config n (K * Select.target n) := by
  obtain ⟨C,v,r₀,l⟩ := t
  have u : 0<fullConstant := by unfold fullConstant countConstant bound rankConstant;positivity
  apply from_singular
  refine ⟨fullConstant+C,by positivity,r₀,?_⟩
  intro r g h a
  obtain ⟨D,y⟩ := l r g h a
  refine ⟨D,?_⟩
  rw [Scheme.SingularCost,decompose,mul_add]
  exact (add_le_add (covered_total D) y).trans_eq (by ring)

end
end Heal.Split.Large

/-! ## AffineZero -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


section
variable {K : Type} [Field K] {X : Frame K} {c : Col K}

lemma gap_rel (a : c.a+c.u+c.v = 0) (u : mult X c = ⟨0,0,0⟩) :
    scaleCol c.u (gap (X 1) (X 0)) = scaleCol (-c.v) (gap (X 2) (X 0)) := by
  simp only [mult,Col.mk.injEq] at u
  apply col_ext <;> simp only [scaleCol,gap]
  · linear_combination u.1 - (X 0).a*a
  · linear_combination u.2.1 - (X 0).u*a
  linear_combination u.2.2 - (X 0).v*a

lemma rel_parallel (a : c.a+c.u+c.v = 0) (u : mult X c = ⟨0,0,0⟩)
    (v : c ≠ ⟨0,0,0⟩) :
    parallel (gap (X 1) (X 0)) (gap (X 2) (X 0)) := by
  let x := gap (X 1) (X 0)
  let y := gap (X 2) (X 0)
  have q : scaleCol c.u x = scaleCol (-c.v) y := gap_rel a u
  simp only [scaleCol,Col.mk.injEq] at q
  by_cases g : c.u=0
  · have h : c.v ≠ 0 := by
      intro t
      exact v (col_ext (by linear_combination a-g-t) g t)
    have e : y = ⟨0,0,0⟩ := by
      rw [g] at q
      simp only [zero_mul] at q
      have s := neg_ne_zero.mpr h
      exact col_ext ((mul_eq_zero.mp q.1.symm).resolve_left s)
        ((mul_eq_zero.mp q.2.1.symm).resolve_left s) ((mul_eq_zero.mp q.2.2.symm).resolve_left s)
    change parallel x y
    rw [e]
    simp [parallel,dep]
  change parallel x y
  refine ⟨⟨?_,?_⟩,?_⟩ <;> apply mul_left_cancel₀ g <;> rw [mul_zero]
  · linear_combination y.u*q.1 - y.a*q.2.1
  · linear_combination y.v*q.1 - y.a*q.2.2
  linear_combination y.v*q.2.1 - y.u*q.2.2

end

lemma prim_mod {q : ℕ} [h : Fact q.Prime] {n : V} (p : Prim n) :
    cast q n ≠ ⟨0,0,0⟩ := by
  intro b
  obtain ⟨x,y,z,g⟩ := p
  have t := congrArg (fun w : ℤ => (w:ZMod q)) g
  simp only [cast,Col.mk.injEq] at b
  simp only [Int.cast_add,Int.cast_mul,Int.cast_one,b.1,b.2.1,b.2.2,mul_zero,add_zero] at t
  exact zero_ne_one t

lemma reduces (q : ℕ) {n : V} {Y : Mat} (u : kills n Y) :
    mult (modFrame q Y) (cast q n) = ⟨0,0,0⟩ := by
  change mult (fun i => cast q (Y i)) (cast q n) = _
  rw [← shift_cast,kills_eq.mp u]
  simp [cast,Count.zero]

end
end Heal.Split.Large

/-! ## Coincident -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


lemma three {K : Type} [CommRing K] (w : Row K) {i j k : Fin 3}
    (a : i≠j) (b : i≠k) (c : j≠k) : w i + w j + w k = w 0+w 1+w 2 := by
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    rcases cases3 k with rfl|rfl|rfl <;> first | exact (a rfl).elim | exact (b rfl).elim | exact (c rfl).elim | ring

lemma pair_sum {K : Type} [Field K] {i j k : Fin 3} (a : i≠j) (b : i≠k) (c : j≠k)
    {w : Row K} (z : w 0+w 1+w 2=0) (f : Row K) (e : f 0*w 0+f 1*w 1+f 2*w 2=0)
    (h : f i=f j) (u : w k ≠ 0) : f k=f j := by
  have t := (three (fun l => f l*w l) a b c).trans e
  rw [h] at t
  apply mul_right_cancel₀ u
  linear_combination t - f j*((three w a b c).trans z)

lemma on_difference {q : ℕ} {n : V} {i j k : Fin 3}
    (a : i≠j) (b : i≠k) (c : j≠k) (z : n.a+n.u+n.v=0)
    (e : (coords n k:ZMod q)=0) : parallel (cast q (delta i j)) (cast q n) := by
  let x : ZMod q := coords n i
  have t : ((coords n i:ℤ):ZMod q) + coords n j + coords n k = 0 := by
    rw [← Int.cast_add,← Int.cast_add,three (coords n) a b c]
    change ((n.a+n.u+n.v:ℤ):ZMod q) = 0
    rw [z,Int.cast_zero]
  have h (l : Fin 3) : (coords n l:ZMod q) = x * (coords (delta i j) l:ZMod q) := by
    have f : coords (delta i j) l = (if i=l then 1 else 0) - (if j=l then 1 else 0) := by
      rw [delta,Equiv.apply_symm_apply]
    rw [f]
    have w : l=i ∨ l=j ∨ l=k := by omega
    rcases w with rfl|rfl|rfl
    · simp [a.symm,x]
    · simp [a]
      unfold x
      linear_combination t-e
    simp [b,c,e]
  have r : cast q n = scaleCol x (cast q (delta i j)) := col_ext (h 0) (h 1) (h 2)
  rw [r]
  unfold parallel dep scaleCol
  exact ⟨⟨by ring,by ring⟩,by ring⟩

lemma all_coincide {q : ℕ} [hq : Fact q.Prime] {n : V} {Y : Mat} {i j : Fin 3}
    (a : i≠j) (g : Transverse q (delta i j) n)
    (e : cast q (Y i)=cast q (Y j)) (l : kills n Y) (z : n.a+n.u+n.v=0) :
    ∀ k, cast q (Y k)=cast q (Y j) := by
  intro k
  by_cases b : i=k
  · rwa [← b]
  by_cases c : j=k
  · rw [← c]
  let w : Row (ZMod q) := fun i => (coords n i:ZMod q)
  have u : w k ≠ 0 := by
    intro y
    rcases g with g|g
    · exact hq.out.ne_one g
    exact g.2 (on_difference a b c z y)
  have h : w 0+w 1+w 2=0 := by
    change (n.a:ZMod q)+n.u+n.v=0
    rw [← Int.cast_add,← Int.cast_add,z,Int.cast_zero]
  have v := reduces q l
  simp only [Col.mk.injEq,mult] at v
  apply col_ext
  · exact pair_sum a b c h (fun i => (cast q (Y i)).a) v.1 (congrArg Col.a e) u
  · exact pair_sum a b c h (fun i => (cast q (Y i)).u) v.2.1 (congrArg Col.u e) u
  exact pair_sum a b c h (fun i => (cast q (Y i)).v) v.2.2 (congrArg Col.v e) u

end
end Heal.Split.Large

/-! ## CapZero -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma nonempty_test {α : Type} [Fintype α] (P : α → Prop)
    (a : avg (fun i => yes (P i)) ≠ 0) : ∃ i, P i := by
  by_contra! h
  exact a (by simp only [avg,no_of (h _),sum_const_zero,zero_div])

lemma success_chart {Y : Mat} (h : D.aux Y ≠ 0) :
    ∃ G, capThree (normForm D.ν) Y G := by
  apply nonempty_test
  intro t
  exact h (by rw [Scheme.aux,Sample.W,t,mul_zero])

lemma all_same {n : V} {Y : Mat} (p : Prim n) (k : kills n Y)
    (z : n.a+n.u+n.v=0) (e : D.aux Y ≠ 0) (m : Mode) (b : checkMode D n Y m) :
    ∀ i j, cast D.q (Y i) = cast D.q (Y j) := by
  obtain ⟨G,h⟩ := success_chart D e
  rcases m with _|⟨i,j⟩
  · have v : Function.Injective (modFrame D.q Y) := b
    have l : (cast D.q n).a+(cast D.q n).u+(cast D.q n).v=0 := by
      simp only [cast,← Int.cast_add,z,Int.cast_zero]
    have t := rel_parallel l (reduces D.q k) (prim_mod p)
    exact (graph_free D.nonsq G (v.ne (by decide : (1 : Fin 3)≠0))
      (v.ne (by decide : (2 : Fin 3)≠0)) (v.ne (by decide : (2 : Fin 3)≠1)) (h 0) (h 1) (h 2) t).elim
  have l := all_coincide (i:=i) (j:=j) (q:=D.q) (Y:=Y) b.1 b.2.1 b.2.2 k z
  exact fun a c => (l a).trans (l c).symm

end
end Heal.Split.Large

/-! ## Eliminate -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section

open Shell

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma joint_pass {x : D.Sources} {Y : Mat} (v : D.test x Y ≠ 0) :
    ∃ g, lastThree D.s D.S D.N (width r) D.q Y x g := by
  apply nonempty_test
  intro h
  apply v
  change (colors (width r):ℝ)^3 * avg (fun g =>
    yes (lastThree D.s D.S D.N (width r) D.q Y x g)) = 0
  rw [h,mul_zero]

lemma kernel_rows {n : V} {Y : Mat} (k : kills n Y) (j : Fin 3) :
    ∑ i, coords n i * vec (Y i) j = 0 := by
  have h := k j
  rcases cases3 j with rfl|rfl|rfl <;> rw [Fin.sum_univ_three] <;> exact h

def signal (s : Params r) (w : s.Noise) (n : V) (j : DigitIndex) :=
  ∑ i, coords n i * digits s (word w i) j

set_option maxHeartbeats 700000 in
lemma nonflat {x : D.Sources} {Y : Mat} {n : V} (u : Y ∈ D.dead x) (p : Prim n)
    (k : kills n Y) (z : n.a+n.u+n.v=0) (v : D.test x Y ≠ 0)
    (w : ∀ i j, D.inputs x i = D.inputs x j)
    (a : ∀ i j, cast D.q (Y i) = cast D.q (Y j)) :
    ∃ j, signal D.s (D.noise x) n j ≠ 0 := by
  by_contra! e
  obtain ⟨g,t⟩ := joint_pass D v
  have l : ∀ i, keys D.S x D.q Y i = keys D.S x D.q Y 0 :=
    fun i => Prod.ext (w i 0) (a i 0)
  have d (i : Fin 3) := t i
  have b := base_box D u
  have j : 0 < D.N := by
    obtain ⟨_,r,s,_⟩ := b.1 0
    omega
  have h := (orbit_iff D.s (D.source x) Y).mp b.2.2.1
  rw [Scheme.source,show D.inputs x = fun _ => D.inputs x 0 from funext fun i => w i 0] at h
  let q := g (keys D.S x D.q Y 0)
  have r := lemma6 D.u.pos (show (0:ℝ) < D.N by exact_mod_cast j) D.prime.pos
    h D.coprime.symm a b.2.1 (Sample.slope q.1) q.2.val
    (fun i => by
      have f : accepted (width _) (spacing D.N D.s.h D.q)
          (tests D.S x (width _) D.N Y i) (g (keys D.S x D.q Y i)) := d i
      rw [l] at f
      exact f) (coords n) (by rw [Fin.sum_univ_three];exact z) (kernel_rows k) e
  exact Count.nonzero p (coords.injective (r.trans (by funext i; rcases cases3 i with rfl|rfl|rfl <;> rfl)))

end
end Heal.Split.Large

/-! ## LocalSignal -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


open Shell

lemma unscale {K : Type} [Field K] {Y : Frame K} {n : Col K} {c : K} (h : c≠0)
    (y : mult (fun i => stretch c (Y i)) n = ⟨0,0,0⟩) : mult Y n = ⟨0,0,0⟩ := by
  simp only [mult,stretch,Col.mk.injEq] at *
  exact ⟨y.1,y.2.1,mul_left_cancel₀ h (by rw [mul_zero];linear_combination y.2.2)⟩

def component {K : Type} (j : ℕ) (v : Col K) := if j = 0 then v.u else if j = 1 then v.v else v.a

lemma component_dvd {p : ℕ} {X : Mat} {n : V}
    (e : mult (modFrame p X) (cast p n) = ⟨0,0,0⟩) (j : ℕ) :
    (p:ℤ) ∣ ∑ i, coords n i * component j (X i) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  rw [Fin.sum_univ_three]
  change ((n.a * component j (X 0) + n.u * component j (X 1) + n.v * component j (X 2):ℤ) : ZMod p) = 0
  simp only [mult,Col.mk.injEq,modFrame,cast] at e
  simp only [Int.cast_add,Int.cast_mul,component]
  split
  · linear_combination e.2.1
  split
  · linear_combination e.2.2
  linear_combination e.1

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def values (x : D.Sources) (j : Site) : Mat :=
  fun i => D.s.raw D.t j (coord j (D.inputs x i)) (D.noise x j i)

lemma values_mod {x : D.Sources} {n : V} (g : fits D.s (D.source x) n) (j : Site) :
    mult (modFrame (D.s.P j) (values D x j)) (cast (D.s.P j) n) = ⟨0,0,0⟩ := by
  letI : Fact (D.s.P j).Prime := ⟨D.s.prime j⟩
  have u : mult (modFrame (D.s.P j) (D.source x)) (cast (D.s.P j) n) = ⟨0,0,0⟩ :=
    (mem_filter.mp (local_mem D.s g (some j))).2
  apply unscale (D.s.own j)
  have v : modFrame (D.s.P j) (D.source x) =
      fun i => stretch (D.s.co j : ZMod (D.s.P j)) (modFrame (D.s.P j) (values D x j) i) :=
    funext fun i => (D.s.realizes D.t (D.inputs x) (D.noise x) i).2 j
  rw [← v]
  exact u

end
end Heal.Split.Large

/-! ## FixedSite -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


open Shell
variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma values_digit (x : D.Sources) (j : DigitIndex) (i : Fin 3) :
    component j.2.val (values D x j.1 i) =
      ((component j.2.val (D.s.localF D.t j.1 (coord j.1 (D.inputs x i)))).val:ℤ)
      + r * digits D.s (word (D.noise x) i) j := by
  simp only [values,component,Params.raw,lift,Nat.cast_add,Nat.cast_mul,digits,word]
  split_ifs <;> rfl

theorem equation29 {x : D.Sources} {n : V} (g : fits D.s (D.source x) n) (z : n.a+n.u+n.v=0)
    (j : DigitIndex) (w : ∀ i l, coord j.1 (D.inputs x i) = coord j.1 (D.inputs x l)) :
    (D.s.P j.1:ℤ) ∣ signal D.s (D.noise x) n j := by
  have h := component_dvd (values_mod D g j.1) j.2.val
  let f : ℤ := (component j.2.val (D.s.localF D.t j.1 (coord j.1 (D.inputs x 0)))).val
  have b (i : Fin 3) : component j.2.val (values D x j.1 i) =
      f + r * digits D.s (word (D.noise x) i) j := by
    rw [values_digit,w i 0]
  have a : (∑ i, coords n i * component j.2.val (values D x j.1 i)) =
      (r:ℤ)*signal D.s (D.noise x) n j := by
    have t : coords n 0 + coords n 1 + coords n 2 = 0 := z
    simp only [signal,Fin.sum_univ_three,b]
    linear_combination f*t
  rw [a] at h
  letI : Fact (D.s.P j.1).Prime := ⟨D.s.prime j.1⟩
  have t : (r : ZMod (D.s.P j.1)) ≠ 0 :=
    Params.p_nonzero (D.s.prime j.1) hr.out (D.s.bigger _).ne'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_natCast] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((mul_eq_zero.mp h).resolve_left t)

end
end Heal.Split.Large

/-! ## SignalSize -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


open Shell

lemma row_bound {n : V} {d : Row ℤ} {m : ℕ} (a : ∀ i, (d i).natAbs ≤ m) :
    (∑ i, coords n i * d i).natAbs ≤ 3*ht n*m := by
  have v : ht ⟨d 0,d 1,d 2⟩ ≤ m := ht_le.mpr ⟨a 0,a 1,a 2⟩
  rw [Fin.sum_univ_three]
  exact (ht_dot n ⟨d 0,d 1,d 2⟩).trans (Nat.mul_le_mul_left _ v)

lemma nonvanishing {n : V} {d : Row ℤ} {m p : ℕ} (a : ∀ i, (d i).natAbs ≤ m)
    (g : (p:ℤ) ∣ ∑ i, coords n i * d i) (e : ∑ i, coords n i * d i ≠ 0) :
    p ≤ 3 * ht n * m := by
  have t := Nat.le_of_dvd (Int.natAbs_pos.mpr e) (Int.natAbs_dvd_natAbs.mpr g)
  rw [Int.natAbs_natCast] at t
  exact t.trans (row_bound a)

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma site_large (j : Site) : 180*(r*width r)^2 < D.s.P j := by
  apply lt_of_le_of_lt _ (D.s.lower j)
  rw [scale,D.u.same]
  have p : 1 ≤ height r j (width r) := by
    unfold height
    split
    · exact le_rfl
    exact Nat.mul_pos hr.out.pos D.u.pos
  exact Nat.mul_le_mul_left _ (le_mul_of_one_le_left (by omega) p)

lemma tall {x : D.Sources} {n : V} (g : fits D.s (D.source x) n)
    (z : n.a+n.u+n.v=0) (j : DigitIndex)
    (w : ∀ i l, coord j.1 (D.inputs x i) = coord j.1 (D.inputs x l))
    (u : signal D.s (D.noise x) n j ≠ 0) :
    60*r^2*width r < ht n := by
  have v (i : Fin 3) : (digits D.s (word (D.noise x) i) j).natAbs ≤ width r := by
    obtain ⟨a,b⟩ := digit_bound D.u (word (D.noise x) i) j
    omega
  have a := nonvanishing v (equation29 D g z j w) u
  by_contra! h
  exact not_lt_of_ge (a.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h)).trans_eq
    (by ring : 3*(60*r^2*width r)*width r=180*(r*width r)^2))) (site_large D _)

lemma words_differ {x : D.Sources} {n : V} (z : n.a+n.u+n.v=0) (j : DigitIndex)
    (u : signal D.s (D.noise x) n j ≠ 0) :
    ∃ i k, (x i).2 ≠ (x k).2 := by
  by_contra! e
  apply u
  have h : ∑ i, coords n i = 0 := by rw [Fin.sum_univ_three];exact z
  change ∑ i, coords n i * digits D.s (x i).2 j = 0
  calc
    _ = ∑ i, coords n i * digits D.s (x 0).2 j := sum_congr rfl fun i _ => by rw [e i 0]
    _ = 0 := by rw [← sum_mul,h,zero_mul]

set_option maxHeartbeats 600000 in
theorem fixed_labels {x : D.Sources} {Y : Mat} {n : V} (u : Y ∈ D.dead x) (p : Prim n)
    (k : kills n Y) (z : n.a+n.u+n.v=0) (g : fits D.s (D.source x) n)
    (v : D.test x Y ≠ 0) (w : ∀ i j, D.inputs x i = D.inputs x j)
    (a : ∀ i j, cast D.q (Y i) = cast D.q (Y j)) :
    60*r^2*width r < ht n ∧ D.test x Y ≤ 401*width r*colors (width r) := by
  letI : NeZero (width r) := ⟨D.u.pos.ne'⟩
  obtain ⟨j,t⟩ := nonflat D u p k z v w a
  obtain ⟨i,l,e⟩ := words_differ D z j t
  have y : keys D.S x D.q Y i = keys D.S x D.q Y l := Prod.ext (w i l) (a i l)
  exact ⟨tall D g z j (fun i l => congrArg (coord j.1) (w i l)) t,
    (digit_saving D.S x D.u (base_box D u).1 y e).1⟩

end
end Heal.Split.Large

/-! ## Singleton -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


lemma puncture {p : ℕ} [Fact p.Prime] {n : V} {X : Frame (ZMod p)} {i j k : Fin 3}
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (w : X i = X j) (v : ¬ parallel (X i) (X k))
    (l : mult X (cast p n) = ⟨0,0,0⟩) : (p:ℤ) ∣ coords n k ∧ (p:ℤ) ∣ n.a+n.u+n.v := by
  obtain ⟨z,h⟩ := finish_pair v
  have d : det ![X i,X k,z] ≠ 0 := by rw [h];exact one_ne_zero
  have m (u t : ZMod p) :
      u * (coords n i:ZMod p) + u * (coords n j:ZMod p) + t * (coords n k:ZMod p) = 0 := by
    obtain ⟨y,q,e,_⟩ := interpolate d u t 0
    have r := (three (fun o => dot y (X o) * (coords n o : ZMod p)) a b c).trans (rel l y)
    rwa [← w,q,e] at r
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · simpa using m 0 1
  have g := m 1 1
  simp only [one_mul,← Int.cast_add,three (coords n) a b c] at g
  exact g

lemma height_of_div {n : V} {k : Fin 3} {p : ℕ} (t : (p:ℤ) ∣ coords n k)
    (h : n.a ≠ 0 ∧ n.u ≠ 0 ∧ n.v ≠ 0) : p ≤ ht n := by
  have b := ht_le.mp (le_refl (ht n))
  have e : coords n k ≠ 0 ∧ (coords n k).natAbs ≤ ht n := by
    rcases cases3 k with rfl|rfl|rfl
    · exact ⟨h.1,b.1⟩
    · exact ⟨h.2.1,b.2.1⟩
    exact ⟨h.2.2,b.2.2⟩
  exact (Int.natAbs_natCast p).symm.le.trans ((Nat.le_of_dvd (Int.natAbs_pos.mpr e.1)
    (Int.natAbs_dvd_natAbs.mpr t)).trans e.2)

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)
lemma grids (x : D.Sources) (i : Fin 3) : Grid D.S (D.inputs x i) :=
  ⟨(x i).1.1.property,(x i).1.2.property⟩

lemma singleton_x {x : D.Sources} {n : V} (g : fits D.s (D.source x) n)
    {i j k : Fin 3} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (e : xs (D.inputs x) i = xs (D.inputs x) j)
    (d : xs (D.inputs x) i ≠ xs (D.inputs x) k) :
    (r:ℤ) ∣ coords n k ∧ (r:ℤ) ∣ n.a+n.u+n.v := by
  have u : mult (modFrame r (D.source x)) (cast r n) = ⟨0,0,0⟩ :=
    (mem_filter.mp (local_mem D.s g none)).2
  have h (l : Fin 3) : modFrame r (D.source x) l = special (xs (D.inputs x) l) :=
    (D.s.realizes D.t (D.inputs x) (D.noise x) l).1
  refine puncture a b c ?_ ?_ u
  · rw [h,h,e]
  rw [h,h]
  exact fun w => d (special_parallel D.s.thirty D.a (grids D x i).1 (grids D x k).1 w)

end
end Heal.Split.Large

/-! ## Shorter -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma raw_size (x : D.Sources) (j : Site) (i : Fin 3) (l : ℕ) :
    (component l (values D x j i)).natAbs ≤ r*width r := by
  have a := D.s.raw_le D.t j (coord j (D.inputs x i)) (D.noise x j i)
  have b := D.s.raw_u D.t j (coord j (D.inputs x i)) (D.noise x j i)
  have c := D.s.raw_v D.t j (coord j (D.inputs x i)) (D.noise x j i)
  rw [D.u.same,← Nat.cast_mul,← Int.natCast_natAbs] at a b c
  unfold values component
  split_ifs <;> omega

lemma lift_equal {x : D.Sources} {n : V} (g : fits D.s (D.source x) n)
    (a : ht n ≤ 60*(r*width r)) (j : Site) :
    mult (values D x j) n = ⟨0,0,0⟩ := by
  have e (l : ℕ) : ∑ i, coords n i * component l (values D x j i) = 0 := by
    by_contra v
    have h := nonvanishing (fun i => raw_size D x j i l) (component_dvd (values_mod D g j) l) v
    exact not_lt_of_ge (h.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 a)).trans_eq
      (by ring : 3*(60*(r*width r))*(r*width r)=180*(r*width r)^2))) (site_large D _)
  have b (l : ℕ) : component l (mult (values D x j) n) = 0 := by
    have h := e l
    rw [Fin.sum_univ_three] at h
    change n.a * component l (values D x j 0) + n.u * component l (values D x j 1) +
      n.v * component l (values D x j 2) = 0 at h
    simp only [component,mult] at h ⊢
    split_ifs at h ⊢ <;> linear_combination h
  exact col_ext (b 2) (b 0) (b 1)

lemma singleton_small {x : D.Sources} {n : V} (g : fits D.s (D.source x) n)
    (t : ht n ≤ 60*(r*width r)) (l : Site) {i j k : Fin 3}
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (e : coord l (D.inputs x i) = coord l (D.inputs x j))
    (d : coord l (D.inputs x i) ≠ coord l (D.inputs x k)) :
    (r:ℤ) ∣ coords n k ∧ (r:ℤ) ∣ n.a+n.u+n.v := by
  have u : mult (modFrame r (values D x l)) (cast r n) = ⟨0,0,0⟩ := by
    unfold modFrame
    rw [← shift_cast,lift_equal D g t]
    simp [cast]
  have h (o : Fin 3) : modFrame r (values D x l) o =
      D.s.localF D.t l (coord l (D.inputs x o)) := D.s.raw_cast D.t _ _ _
  refine puncture a b c ?_ ?_ u
  · rw [h,h,e]
  rw [h,h,Params.localF,Params.localF]
  exact fun w => d (ratio_sep D.a D.s.thirty (idx l) ((grids D x i).atSite l)
    ((grids D x k).atSite l) ((D.t.T l).minor w))

end
end Heal.Split.Large

/-! ## Varied -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


lemma remaining {i j : Fin 3} : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  by_cases a : i ≠ 0 ∧ j ≠ 0
  · exact ⟨0,a⟩
  by_cases b : i ≠ 1 ∧ j ≠ 1
  · exact ⟨1,b⟩
  exact ⟨2,by omega⟩

lemma different {α : Type} {y : Row α} (w : ∃ i j, y i ≠ y j) {i j k : Fin 3}
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (e : y i = y j) : y i ≠ y k := by
  intro u
  obtain ⟨d,t,h⟩ := w
  have r (z : Fin 3) : y i = y z := by
    have v : z=i ∨ z=j ∨ z=k := by omega
    rcases v with rfl|rfl|rfl
    · rfl
    · exact e
    exact u
  exact h ((r d).symm.trans (r t))

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)
def varied (x : D.Sources) := ∃ i j, D.inputs x i ≠ D.inputs x j

lemma variation {x : D.Sources} (v : varied D x) :
    ∃ l : Site, ∃ i j, coord l (D.inputs x i) ≠ coord l (D.inputs x j) := by
  obtain ⟨i,j,e⟩ := v
  by_contra! h
  exact e (Prod.ext (h 0 i j) (h 3 i j))

lemma variable_labels {x : D.Sources} {n : V} (g : fits D.s (D.source x) n)
    (f : D.filtered x) (v : varied D x) (t : ht n ≤ 60*(r*width r)) :
    ∃ k, (r:ℤ) ∣ coords n k ∧ (r:ℤ) ∣ n.a+n.u+n.v := by
  obtain ⟨l,w⟩ := variation D v
  have o : vand (fun i => coord l (D.inputs x i)) = 0 := by
    unfold coord
    split_ifs
    · exact f.2.2.1
    exact f.2.1
  obtain ⟨i,j,a,e⟩ := (vand_zero _).mp o
  obtain ⟨k,b,c⟩ := remaining (i:=i) (j:=j)
  exact ⟨k,singleton_small D g t l a b c e (different w a b c e)⟩

lemma big_repeat {x : D.Sources} {n : V} (g : fits D.s (D.source x) n)
    (h : n.a ≠ 0 ∧ n.u ≠ 0 ∧ n.v ≠ 0) (v : varied D x)
    {i j : Fin 3} (a : i ≠ j) (l : D.inputs x i = D.inputs x j)
    (w : (x i).2 = (x j).2) :
    180*(r*width r)^2 < ht n := by
  obtain ⟨o,y⟩ := variation D v
  obtain ⟨k,b,c⟩ := remaining (i:=i) (j:=j)
  have d := different y a b c (congrArg (coord o) l)
  letI : Fact (D.s.P o).Prime := ⟨D.s.prime o⟩
  have f : mult (modFrame (D.s.P o) (D.source x)) (cast (D.s.P o) n) = ⟨0,0,0⟩ :=
    (mem_filter.mp (local_mem D.s g (some o))).2
  have t (z : Fin 3) : modFrame (D.s.P o) (D.source x) z =
      D.s.ordinary D.t o (coord o (D.inputs x z)) ((x z).2 o) :=
    (D.s.realizes D.t (D.inputs x) (D.noise x) z).2 o
  apply (site_large D o).trans_le
  apply height_of_div (k:=k) _ h
  apply (puncture a b c _ _ f).1
  · rw [t,t,l,w]
  rw [t,t]
  exact fun z => d (Params.parallel_coord D.a ((grids D x i).atSite o)
    ((grids D x k).atSite o) z)

end
end Heal.Split.Large

/-! ## TwoPrices -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma two_keys {x : D.Sources} {Y : Mat} (b : inBox D.N Y)
    (d : ∃ i j, keys D.S x D.q Y i ≠ keys D.S x D.q Y j) :
    D.test x Y ≤ colors (width r) := by
  letI : NeZero (width r) := ⟨D.u.pos.ne'⟩
  obtain ⟨i,j,t⟩ := d
  have g := equation14 (m:=width r) (keys D.S x D.q Y) (spacing D.N D.s.h D.q)
    (w:=tests D.S x (width r) D.N Y) (fun i => small_vec D.u (b i) _)
  exact g.2.1 i j t

lemma price_changed {x : D.Sources} {n : V} {Y : Mat} (b : inBox D.N Y)
    (g : fits D.s (D.source x) n)
    (h : n.a ≠ 0 ∧ n.u ≠ 0 ∧ n.v ≠ 0) (v : varied D x) :
    D.test x Y ≤ colors (width r) ∧
    (ht n ≤ 180*(r*width r)^2 → D.test x Y ≤ 401*width r) := by
  letI : NeZero (width r) := ⟨D.u.pos.ne'⟩
  have t : ∃ i j, keys D.S x D.q Y i ≠ keys D.S x D.q Y j := by
    obtain ⟨i,j,e⟩ := v
    exact ⟨i,j,fun y => e (congrArg Prod.fst y)⟩
  refine ⟨two_keys D b t,?_⟩
  intro l
  by_cases d : Function.Injective (keys D.S x D.q Y)
  · have w := equation14 (m:=width r) (keys D.S x D.q Y) (spacing D.N D.s.h D.q)
      (w:=tests D.S x (width r) D.N Y) (fun i => small_vec D.u (b i) _)
    have j : (1:ℝ) ≤ width r := by exact_mod_cast D.u.pos
    exact (w.1 d).trans (by linarith)
  unfold Function.Injective at d
  push_neg at d
  obtain ⟨i,j,e,a⟩ := d
  have z : (x i).2 ≠ (x j).2 :=
    fun y => (not_lt_of_ge l) (big_repeat D g h v a (congrArg Prod.fst e) y)
  obtain ⟨k,s,u⟩ := remaining (i:=i) (j:=j)
  exact (digit_saving D.S x D.u b e z).2 k (different t a s u e)

end
end Heal.Split.Large

/-! ## Fees -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def sigma (n : V) := n.a+n.u+n.v
def support3 (n : V) := n.a ≠ 0 ∧ n.u ≠ 0 ∧ n.v ≠ 0

def ticket (x : D.Sources) (n : V) : ℝ :=
  if varied D x then
    if ht n ≤ 180*(r*width r)^2 then 401*width r else colors (width r)
  else if 60*r^2*width r < ht n then 401*width r*colors (width r) else 0

def feeA (x : D.Sources) (n : V) : ℝ :=
  if short D n then (if sigma n = 0 then ticket D x n / D.q else 1) else 0

lemma ticket_nn (x : D.Sources) (n : V) : 0 ≤ ticket D x n := by
  unfold ticket
  split_ifs <;> positivity

lemma feeA_nn (x : D.Sources) (n : V) : 0 ≤ feeA D x n := by
  have t := ticket_nn D x n
  unfold feeA
  split_ifs <;> positivity

lemma zero_ticket {x : D.Sources} {Y : Mat} {n : V} {m : Mode}
    (h : Y ∈ sliceSet D x n m) (g : fits D.s (D.source x) n) (t : support3 n)
    (z : sigma n = 0) (w : D.aux Y ≠ 0) (v : D.test x Y ≠ 0) :
    D.test x Y ≤ ticket D x n := by
  obtain ⟨u,p,k,b⟩ := mem_filter.mp h
  unfold ticket
  split
  · rename_i a
    have y := price_changed D (base_box D u).1 g t a
    split
    · exact y.2 (by assumption)
    exact y.1
  rename_i a
  unfold varied at a
  push_neg at a
  have y := fixed_labels D u p k z g v a (all_same D p k z w m b)
  rw [if_pos y.1];exact y.2

lemma price_arith {q : ℕ} (a : 0<q) {u w t : ℝ} (b : w ≤ (q:ℝ)^2)
    (h : 0 ≤ w) (c : u ≤ t) (e : 0 ≤ t) : w*u ≤ 4*(q:ℝ)^3*(t/q) := by
  apply (mul_le_mul_of_nonneg_left c h).trans
  apply (mul_le_mul_of_nonneg_right b e).trans
  rw [show 4*(q:ℝ)^3*(t/q)=4*((q:ℝ)^2*t) by field_simp;ring]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

lemma priceA {x : D.Sources} {Y : Mat} {n : V} {m : Mode}
    (h : Y ∈ sliceSet D x n m) (g : fits D.s (D.source x) n) (t : support3 n)
    (s : short D n) : D.aux Y * D.test x Y ≤ 4*(index D m:ℝ)^3*feeA D x n := by
  have e := feeA_nn D x n
  by_cases w : D.aux Y = 0
  · rw [w,zero_mul];positivity
  by_cases v : D.test x Y = 0
  · rw [v,mul_zero];positivity
  rw [feeA,if_pos s]
  by_cases z : sigma n = 0
  · rw [if_pos z]
    cases m with
    | none =>
      obtain ⟨_,p,k,b⟩ := mem_filter.mp h
      have a := all_same D p k z w none b
      have d : Function.Injective (modFrame D.q Y) := b
      exact ((by decide : (0:Fin 3) ≠ 1) (d (a 0 1))).elim
    | some y =>
      exact price_arith D.prime.pos (W_any _ _) (mul_nonneg (by positivity) (prob_nn _))
        (zero_ticket D h g t z w v) (ticket_nn D x n)
  rw [if_neg z,mul_one]
  exact slice_price D h

end
end Heal.Split.Large

/-! ## Weighted -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

set_option maxHeartbeats 650000 in
lemma weighted {x : D.Sources} {n : V} {d : ℕ} {T : Finset Mat} {F : ℝ}
    (f : 0 ≤ F) (a : 0 < d) (l : 0 < ht n)
    (c : T.card*D.s.h^6*(d*ht n)^3 ≤ 4^8*(72*D.N^2)^3*(D.images x).card)
    (v : ∀ Y ∈ T, D.relevant x Y)
    (u : ∀ Y ∈ T, D.aux Y * D.test x Y ≤ 4*(d:ℝ)^3*F) :
    ∑ Y ∈ T, paid D x Y ≤ bound*(D.N:ℝ)^6*(factorH D.s n*F) := by
  have y (Y) (g : Y ∈ T) : paid D x Y ≤
      4*(d:ℝ)^3/(D.images x).card*(D.s.h:ℝ)^8*F := by
    rw [paid,Scheme.charge,if_pos (v Y g),mul_right_comm,div_mul_eq_mul_div (4*(d:ℝ)^3)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (u Y g)
      (Nat.cast_nonneg (D.images x).card)) (by positivity : 0≤(D.s.h:ℝ)^8)
  apply (sum_le_sum y).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc (bound*(D.N:ℝ)^6)]
  exact mul_le_mul_of_nonneg_right (mode_arith a l (orbit_pos _) c) f

lemma weightA (x : D.Sources) (n : V) (g : fits D.s (D.source x) n) (t : support3 n)
    (s : short D n) :
    ∑ Y ∈ ordinary D x n, paid D x Y ≤
      bound*(D.N:ℝ)^6*(factorH D.s n * (10*feeA D x n)) := by
  have l : 0 < ht n := ht_pos.mpr (fun u => t.1 (congrArg Col.a u))
  have y (m : Mode) : ∑ Y ∈ sliceSet D x n m, paid D x Y ≤
      bound*(D.N:ℝ)^6*(factorH D.s n*feeA D x n) :=
    weighted D (feeA_nn D x n) (index_pos D m) l (slice_count D x n m)
      (fun _ v => (mem_filter.mp (mem_filter.mp v).1).2.1) (fun _ v => priceA D v g t s)
  apply le_trans (b:=∑ m : Mode, ∑ Y ∈ sliceSet D x n m, paid D x Y)
  · exact union_cost (paid_nn D x)
  have z := sum_le_sum (s:=univ) (fun m _ => y m)
  have q : Fintype.card Mode = 10 := by simp [Mode]
  rw [sum_const,card_univ,q,nsmul_eq_mul,Nat.cast_ofNat] at z
  exact z.trans_eq (by ring)

end
end Heal.Split.Large

/-! ## ExFee -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def identical (x : D.Sources) := ∀ i j, x i = x j
def specialCase (x : D.Sources) (n : V) := identical D x ∧ sigma n = 0
def exNormal (n : V) := (D.q:ℤ) ∣ sigma n ∧ ∃ k, (D.q:ℤ) ∣ coords n k

def linked (x : D.Sources) (n : V) :=
  (D.dead x).filter (fun Y => Prim n ∧ kills n Y ∧ exception D n Y)

def feeB (x : D.Sources) (n : V) : ℝ :=
  if exNormal D n ∧ ¬specialCase D x n then D.q * (colors (width r):ℝ) else 0

lemma feeB_nn (x : D.Sources) (n : V) : 0 ≤ feeB D x n := by
  unfold feeB
  split <;> positivity

lemma linked_count (x : D.Sources) (n : V) (p : Prim n) :
    (linked D x n).card*D.s.h^6*(1*ht n)^3 ≤
      4^8*(72*D.N^2)^3*(D.images x).card := by
  have q (Z) (h : Z ∈ linked D x n) := base_box D (mem_filter.mp h).1
  exact equation22_count D.s (sources_good D x) p (Nat.coprime_one_left _)
    (w:=Count.zero) (Or.inl rfl) (fun Z h => (q Z h).1) (fun Z h => (q Z h).2.1)
    (fun Z h => (q Z h).2.2.1) (fun Z h => (q Z h).2.2.2)
    (fun _ h => (mem_filter.mp h).2.2.1) (fun _ _ _ => one_dvd _)

lemma priceB {x : D.Sources} {n : V} {Y : Mat} (v : ¬ specialCase D x n)
    (h : Y ∈ linked D x n) : D.aux Y * D.test x Y ≤ 4*((1:ℕ):ℝ)^3*feeB D x n := by
  obtain ⟨u,_,_,⟨i,j,a⟩,_,_,k,_,_,_,_,_,t,d,_⟩ := mem_filter.mp h
  have w : D.aux Y ≤ 2*(D.q:ℝ) := W_two _ a
  have b := two_keys D (x:=x) (base_box D u).1 ⟨i,j,fun g => a (congrArg Prod.snd g)⟩
  have y : 0 ≤ D.aux Y := mul_nonneg (by positivity) (prob_nn _)
  apply (mul_le_mul_of_nonneg_left b y).trans
  apply (mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (colors (width r)))).trans
  rw [feeB,if_pos (show exNormal D n ∧ ¬ specialCase D x n from ⟨⟨t,k,d⟩,v⟩)]
  rw [Nat.cast_one,one_pow,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma weightB (x : D.Sources) (n : V) (p : Prim n) (v : ¬specialCase D x n) :
    ∑ Y ∈ linked D x n, paid D x Y ≤
      bound*(D.N:ℝ)^6*(factorH D.s n * feeB D x n) :=
  weighted D (feeB_nn D x n) (by decide : 0<1) (ht_pos.mpr (Count.nonzero p))
    (linked_count D x n p) (fun _ g => (mem_filter.mp (mem_filter.mp g).1).2.1)
    (fun _ g => priceB D v g)

end
end Heal.Split.Large

/-! ## Collect -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def candidates (x : D.Sources) :=
  (box (8*D.N^2)).filter (fun n => Prim n ∧ support3 n ∧ fits D.s (D.source x) n ∧
    D.filtered x ∧ D.chosenDet x = 0)

def listA (x : D.Sources) (n : V) := if short D n then ordinary D x n else ∅
def listB (x : D.Sources) (n : V) := if specialCase D x n then ∅ else linked D x n
def listC (x : D.Sources) (n : V) := if specialCase D x n then linked D x n else ∅
def threeLists (x : D.Sources) (n : V) := listA D x n ∪ listB D x n ∪ listC D x n

lemma checklist {x : D.Sources} {Y : Mat} (h : Y ∈ rest D x) :
    Y ∈ (candidates D x).biUnion (threeLists D x) := by
  obtain ⟨u,n,p,k,l,t,g,_⟩ := rest_cases D h
  obtain ⟨b,v,e⟩ := mem_filter.mp u
  obtain ⟨j,f⟩ := D.compatible b v
  have z := (mem_sdiff.mp h).2
  refine mem_biUnion.mpr ⟨n,mem_filter.mpr ⟨mem_box.mpr l,p,t,g,f,j.symm.trans e⟩,?_⟩
  by_cases a : ∃ m, checkMode D n Y m
  · obtain ⟨m,d⟩ := a
    have o : Y ∈ ordinary D x n :=
      mem_biUnion.mpr ⟨m,mem_univ _,mem_filter.mpr ⟨u,p,k,d⟩⟩
    have s : short D n := lt_of_not_ge fun w =>
      z (mem_biUnion.mpr ⟨n,mem_filter.mpr ⟨mem_box.mpr l,g,w⟩,o⟩)
    exact mem_union_left _ (mem_union_left _ (by rwa [listA,if_pos s]))
  have y : Y ∈ linked D x n := mem_filter.mpr ⟨u,p,k,no_mode D p t (not_exists.mp a)⟩
  by_cases c : specialCase D x n
  · exact mem_union_right _ (by rwa [listC,if_pos c])
  exact mem_union_left _ (mem_union_right _ (by rwa [listB,if_neg c]))

def capCost (x : D.Sources) (n : V) := ∑ Y ∈ listC D x n, paid D x Y

def sieve (x : D.Sources) (n : V) := factorH D.s n * (10*feeA D x n + feeB D x n)

lemma union_le {T U : Finset Mat} (x : D.Sources) :
    ∑ Y ∈ T ∪ U, paid D x Y ≤ (∑ Y ∈ T, paid D x Y) + ∑ Y ∈ U, paid D x Y :=
  (le_add_of_nonneg_right (sum_nonneg (s:=T ∩ U) (fun Y _ => paid_nn D x Y))).trans_eq
    (sum_union_inter ..)

lemma costABC {x : D.Sources} {n : V} (h : n ∈ candidates D x) :
    ∑ Y ∈ threeLists D x n, paid D x Y ≤
      bound*(D.N:ℝ)^6*sieve D x n + capCost D x n := by
  obtain ⟨_,p,t,g,_⟩ := mem_filter.mp h
  apply (union_le D x).trans
  apply add_le_add _ le_rfl
  rw [sieve,mul_add,mul_add]
  apply (union_le D x).trans
  apply add_le_add
  · unfold listA
    split
    · exact weightA D x n g t (by assumption)
    rw [sum_empty,feeA,if_neg (by assumption)]
    simp
  unfold listB
  split
  · rw [sum_empty]
    have j := bound_pos
    have z := feeB_nn D x n
    unfold factorH
    positivity
  exact weightB D x n p (by assumption)

end
end Heal.Split.Large

/-! ## Reduction -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)
def incidence := ∑ x, ∑ n ∈ candidates D x, sieve D x n
def aligned := ∑ x, ∑ n ∈ candidates D x, capCost D x n

theorem collect :
    uncovered D ≤ bound*(D.N:ℝ)^6 * incidence D + aligned D := by
  have e (x : D.Sources) :
      ∑ Y ∈ rest D x, paid D x Y ≤ bound*(D.N:ℝ)^6 * (∑ n ∈ candidates D x, sieve D x n)
        + ∑ n ∈ candidates D x, capCost D x n := by
    have t : rest D x ⊆ (candidates D x).biUnion (threeLists D x) := fun _ v => checklist D v
    apply (sum_le_sum_of_subset_of_nonneg t (fun Y _ _ => paid_nn D x Y)).trans
    apply (union_cost (paid_nn D x)).trans
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun _ v => costABC D v)
  rw [incidence,aligned,mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun x _ => e x)

def FinalCosts := ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∃ r₀ : ℕ,
  ∀ r : ℕ, r₀ ≤ r → ∀ h : Fact r.Prime, r%3 = 1 →
    ∃ D : @Scheme r h, (r:ℝ)^2 * incidence D ≤ A*D.size ∧
      (r:ℝ)^2 * aligned D ≤ B*(D.N:ℝ)^6*D.size

theorem from_costs (t : FinalCosts) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Select.Config n (K * Select.target n) := by
  obtain ⟨A,B,u,v,r₀,l⟩ := t
  have a := bound_pos
  apply from_rest
  refine ⟨bound*A+B,by positivity,r₀,?_⟩
  intro r g h j
  obtain ⟨D,b,c⟩ := l r g h j
  refine ⟨D,?_⟩
  apply (mul_le_mul_of_nonneg_left (collect D) (sq_nonneg (r:ℝ))).trans
  rw [mul_add,mul_left_comm]
  exact (add_le_add (mul_le_mul_of_nonneg_left b (by positivity :
    0≤bound*(D.N:ℝ)^6)) c).trans_eq (by ring)

end
end Heal.Split.Large

/-! ## Step -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


open Shell

section
variable {i j k : Fin 3} {Y : Mat} {n : V}
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (p : Prim n) (u : sigma n = 0)

include a b c p u in
lemma bezout : ∃ t w : ℤ, t * coords n i + w * coords n k = 1 := by
  obtain ⟨x,y,z,e⟩ := p
  let f : Row ℤ := ![x,y,z]
  have h : f i * coords n i + f j * coords n j + f k * coords n k = 1 :=
    (three (fun r => f r * coords n r) a b c).trans e
  have t := (three (coords n) a b c).trans u
  exact ⟨f i - f j,f k - f j,by linear_combination h - f j*t⟩

include a b c u in
lemma difference_row (g : kills n Y) (l : Fin 3) :
    coords n i * (vec (Y i) l - vec (Y j) l) + coords n k * (vec (Y k) l - vec (Y j) l) = 0 := by
  have z := kernel_rows g l
  rw [Fin.sum_univ_three] at z
  have v := (three (fun t => coords n t * vec (Y t) l) a b c).trans z
  have t := (three (coords n) a b c).trans u
  linear_combination v - vec (Y j) l*t

def stepForm (h : ℕ) (Y : Mat) (n : V) (i j k : Fin 3) (z : V) :=
  diff (Y i) (Y j) = scaleCol ((h:ℤ)*coords n k) z ∧
  diff (Y k) (Y j) = scaleCol (-(h:ℤ)*coords n i) z

lemma vec_diff_scale {x y v : V} {d : ℤ} :
    diff x y = scaleCol d v ↔ ∀ l, vec x l-vec y l = d*vec v l := by
  simp only [Count.diff,scaleCol,Col.mk.injEq]
  constructor
  · rintro ⟨x,y,z⟩ l
    rcases cases3 l with rfl|rfl|rfl
    · exact x
    · exact y
    exact z
  exact fun h => ⟨h 0,h 1,h 2⟩

include a b c p u in
theorem equation33 {h : ℕ} (g : kills n Y)
    (v : ∀ i j, cast h (Y i) = cast h (Y j)) :
    ∃ z : V, stepForm h Y n i j k z := by
  obtain ⟨t,w,d⟩ := bezout a b c p u
  have l (o : Fin 3) : (h:ℤ) ∣
      w * (vec (Y i) o - vec (Y j) o) - t * (vec (Y k) o - vec (Y j) o) :=
    dvd_sub (dvd_mul_of_dvd_right (cast_vec (v i j) o) w)
      (dvd_mul_of_dvd_right (cast_vec (v k j) o) t)
  choose m e using l
  let z := coords.symm m
  have y (o : Fin 3) : vec z o = m o := congrFun (coords.apply_symm_apply m) o
  refine ⟨z,vec_diff_scale.mpr ?_,vec_diff_scale.mpr ?_⟩
  · intro o
    rw [y]
    have f := difference_row a b c u g o
    linear_combination -(vec (Y i) o - vec (Y j) o)*d + coords n k * e o + t*f
  intro o
  rw [y]
  have f := difference_row a b c u g o
  linear_combination -(vec (Y k) o - vec (Y j) o)*d - coords n i * e o + w*f

end

end
end Heal.Split.Large

/-! ## StepSize -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


lemma coord_abs {n : V} (t : support3 n) (i : Fin 3) :
    0 < (coords n i).natAbs ∧ (coords n i).natAbs ≤ ht n := by
  have b := ht_le.mp (le_refl (ht n))
  rcases cases3 i with rfl|rfl|rfl
  · exact ⟨Int.natAbs_pos.mpr t.1,b.1⟩
  · exact ⟨Int.natAbs_pos.mpr t.2.1,b.2.1⟩
  exact ⟨Int.natAbs_pos.mpr t.2.2,b.2.2⟩

lemma size3 {n : V} {i j k : Fin 3} (a : i≠j) (b : i≠k) (c : j≠k) (u : sigma n=0) :
    ht n ≤ (coords n i).natAbs + (coords n k).natAbs := by
  have d := (three (coords n) a b c).trans u
  have l (t : Fin 3) : (coords n t).natAbs ≤ (coords n i).natAbs + (coords n k).natAbs := by
    have r : t=i ∨ t=j ∨ t=k := by omega
    rcases r with rfl|rfl|rfl <;> omega
  exact ht_le.mpr ⟨l 0,l 1,l 2⟩

lemma in_range {N : ℕ} {x : V} (u : Project.Box N x) : ht x ≤ 2*N := by
  unfold Project.Box at u
  rw [ht_le]
  omega

lemma step_size {N h : ℕ} {Y : Mat} {n z : V} {i j k : Fin 3}
    (a : i≠j) (b : i≠k) (c : j≠k) (u : sigma n=0) (l : inBox N Y)
    (v : Function.Injective Y) (w : stepForm h Y n i j k z) :
    z ≠ Count.zero ∧ h * (coords n k).natAbs * ht z ≤ 4*N ∧ h * ht n * ht z ≤ 8*N := by
  have d : z ≠ Count.zero := by
    intro e
    exact a (v (diff_eq.mp (w.1.trans (by rw [e];simp [scaleCol,Count.zero]))))
  have g := ht_diff (in_range (l i)) (in_range (l j))
  have f := ht_diff (in_range (l k)) (in_range (l j))
  rw [w.1,ht_scale,Int.natAbs_mul,Int.natAbs_natCast] at g
  rw [w.2,ht_scale,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] at f
  refine ⟨d,by omega,?_⟩
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left h (size3 a b c u))).trans
  rw [mul_add,add_mul]
  omega

lemma step_inj {h : ℕ} {X Y : Mat} {n z : V} {i j k : Fin 3}
    (a : i≠j) (b : i≠k) (c : j≠k) (l : X j=Y j)
    (f : stepForm h X n i j k z) (g : stepForm h Y n i j k z) : X=Y := by
  have d (o : Fin 3) (e : diff (X o) (X j) = diff (Y o) (Y j)) : X o = Y o := by
    rw [l] at e
    simp only [Count.diff,Col.mk.injEq,sub_left_inj] at e
    exact col_ext e.1 e.2.1 e.2.2
  funext o
  have r : o=i ∨ o=j ∨ o=k := by omega
  rcases r with rfl|rfl|rfl
  · exact d _ (f.1.trans g.1.symm)
  · exact l
  exact d _ (f.2.trans g.2.symm)

end
end Heal.Split.Large

/-! ## Segment -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def seq (x : D.Sources) (n : V) (i j k : Fin 3) :=
  (listC D x n).filter (fun Y => i≠j ∧ i≠k ∧ j≠k ∧
    cast D.q (Y i)=cast D.q (Y j) ∧ (D.q:ℤ) ∣ coords n k)

lemma seq_cases {x : D.Sources} {n : V} {Y : Mat} (e : Y ∈ listC D x n) :
    ∃ i j k, Y ∈ seq D x n i j k := by
  have f := e
  rw [listC] at f
  split at f
  · obtain ⟨_,_,_,_,i,j,k,a,b,c,d,_,_,v,_⟩ := mem_filter.mp f
    exact ⟨i,j,k,mem_filter.mpr ⟨e,a,b,c,d,v⟩⟩
  simp at f

lemma listC_props {x : D.Sources} {n : V} {Y : Mat} (u : Y ∈ listC D x n) :
    specialCase D x n ∧ Y ∈ D.dead x ∧ Prim n ∧ kills n Y ∧ exception D n Y := by
  rw [listC] at u
  split at u
  · exact ⟨by assumption,mem_filter.mp u⟩
  simp at u

lemma common_source {x : D.Sources} {Y : Mat} (a : identical D x)
    (t : Y ∈ D.dead x) (i j : Fin 3) : cast D.s.h (Y i) = cast D.s.h (Y j) := by
  obtain ⟨G,_,g⟩ := (orbit_iff D.s (D.source x) Y).mp (base_box D t).2.2.1
  have b : D.source x i = D.source x j := by
    change D.s.source D.t (label D.S (x i).1) (x i).2 =
      D.s.source D.t (label D.S (x j).1) (x j).2
    rw [a i j]
  rw [g i,g j,b]

def radius (n : V) := 8*(D.N:ℝ) / ((D.s.h:ℝ)*ht n)
lemma radius_nn (n : V) : 0 ≤ radius D n := by unfold radius;positivity

lemma seq_step {x : D.Sources} {n : V} {i j k : Fin 3} {Y : Mat}
    (e : Y ∈ seq D x n i j k) :
    ∃ z ∈ offsets (radius D n), stepForm D.s.h Y n i j k z := by
  obtain ⟨l,a,b,c,_⟩ := mem_filter.mp e
  obtain ⟨⟨y,s⟩,u,p,t,_⟩ := listC_props D l
  obtain ⟨z,w⟩ := equation33 a b c p s t (common_source D y u)
  have d := base_box D u
  obtain ⟨v,_,m⟩ := step_size a b c s d.1 d.2.1 w
  refine ⟨z,offsets_mem.mpr ⟨v,Nat.le_floor ?_⟩,w⟩
  have h : 0<D.s.h := Nat.mul_pos hr.out.pos D.s.Lpos
  have r := ht_pos.mpr (Count.nonzero p)
  rw [radius,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast m

end
end Heal.Split.Large

/-! ## GapBound -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


open Shell
lemma price_gap {m N d : ℕ} (a : 0<m) (_b : 0<N) (c : 0<d) (e : d ≤ 4*N) :
    price m ((d:ℝ)/N) * colors m ≤ 404*N/(d:ℝ) := by
  have h : (d:ℝ) ≤ 4*N := by exact_mod_cast e
  have k : (0:ℝ) < d := by positivity
  calc
    _ = 400*N/(d:ℝ)+1 := by
      unfold price widthCell colors
      push_cast
      field_simp
      ring
    _ ≤ _ := by rw [div_add_one k.ne',div_le_div_iff_of_pos_right k];linarith

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma height_gap {Y : Mat} {i j : Fin 3} (x : D.Sources) :
    ∃ l, |tests D.S x (width r) D.N Y i l - tests D.S x (width r) D.N Y j l| =
      (ht (diff (Y i) (Y j)):ℝ)/D.N := by
  obtain ⟨o,h⟩ := largest (diff (Y i) (Y j))
  refine ⟨.inr o,?_⟩
  change |(vec (Y i) o:ℝ)/D.N - (vec (Y j) o:ℝ)/D.N| = _
  have e : vec (diff (Y i) (Y j)) o = vec (Y i) o - vec (Y j) o := by
    rcases cases3 o with rfl|rfl|rfl <;> rfl
  rw [e,Int.cast_sub] at h
  rw [← sub_div,abs_div,h,abs_of_nonneg (Nat.cast_nonneg D.N)]

set_option maxHeartbeats 600000 in
theorem step_price {x : D.Sources} {Y : Mat} {n z : V} {i j k : Fin 3}
    (u : Y ∈ seq D x n i j k) (g : stepForm D.s.h Y n i j k z) :
    D.test x Y ≤ 404*D.N/((D.s.h:ℝ)*(coords n k).natAbs*ht z) := by
  letI : NeZero (width r) := ⟨D.u.pos.ne'⟩
  obtain ⟨l,a,b,c,e,_⟩ := mem_filter.mp u
  obtain ⟨⟨w,y⟩,s,_,_,⟨o,t,h⟩,_⟩ := listC_props D l
  have f := base_box D s
  let d := ht (diff (Y i) (Y j))
  have p : 0 < d := ht_pos.mpr (fun v => a (f.2.1 (diff_eq.mp v)))
  have v : keys D.S x D.q Y i = keys D.S x D.q Y j :=
    Prod.ext (congrArg (fun b : D.s.Key D.S => label D.S b.1) (w i j)) e
  have zt : ∃ r, keys D.S x D.q Y i ≠ keys D.S x D.q Y r := by
    by_contra! hall
    exact h (congrArg Prod.snd ((hall o).symm.trans (hall t)))
  obtain ⟨r',h'⟩ := zt
  obtain ⟨m,t⟩ := height_gap D (Y:=Y) (i:=i) (j:=j) x
  have hN : 0<D.N := by have g : 2≤D.N := (box_lower D.u).2;omega
  have r1 := price_last (m:=width r) (keys D.S x D.q Y) (spacing D.N D.s.h D.q)
    (w:=tests D.S x (width r) D.N Y) (fun i => small_vec D.u (f.1 i) _) v
    (show 0 < (d:ℝ)/D.N by positivity) m t.ge
  have val : d = D.s.h*(coords n k).natAbs*ht z := by
    rw [show d = ht (diff (Y i) (Y j)) from rfl,g.1,ht_scale,Int.natAbs_mul,Int.natAbs_natCast]
  have j1 := price_gap D.u.pos hN p (val.le.trans (step_size a b c y f.1 f.2.1 g).2.1)
  apply (r1.2 r' h').trans
  apply j1.trans_eq
  rw [val,Nat.cast_mul,Nat.cast_mul]

end
end Heal.Split.Large

/-! ## OneSegment -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma orbit_loss {x : D.Sources} {Y : Mat} (v : Y ∈ D.dead x) :
    (D.s.h:ℝ)^8/(D.images x).card ≤ 4^8*(D.s.h:ℝ)^5 := by
  have h : 0 < D.s.h := Nat.mul_pos hr.out.pos D.s.Lpos
  have t : 0 < (D.images x).card := orbit_pos _
  have d := base_box D v
  have s := orbit_bound D.s (D.source x) (sources_good D x)
  have w := (equation21 D.s d.1 d.2.1 d.2.2.2 d.2.2.1).1
  rw [w] at s
  have a := Nat.le_of_dvd h (rank_dvd D.s (X:=D.source x))
  have c : D.s.h^8 ≤ 4^8 * D.s.h^5 * (D.images x).card := by
    apply s.trans
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 3))).trans_eq
      (by ring)
  rw [div_le_iff₀ (Nat.cast_pos.mpr t)]
  exact_mod_cast c

def coeff (n : V) (k : Fin 3) :=
  808 * (4:ℝ)^8 * D.s.h^4 * D.q * D.N / (coords n k).natAbs

lemma coeff_nn (n : V) (k : Fin 3) : 0 ≤ coeff D n k := by unfold coeff;positivity

set_option maxHeartbeats 600000 in
theorem one_segment {x : D.Sources} {Y : Mat} {n z : V} {i j k : Fin 3}
    (b : support3 n) (u : Y ∈ seq D x n i j k) (g : stepForm D.s.h Y n i j k z) :
    paid D x Y ≤ coeff D n k * Count.cost z := by
  obtain ⟨l,f,r,c,_⟩ := mem_filter.mp u
  obtain ⟨v,s,_,_,⟨o,t,h⟩,_⟩ := listC_props D l
  have w := base_box D s
  have t1 := ht_pos.mpr (step_size f r c v.2 w.1 w.2.1 g).1
  have t2 := (coord_abs b k).1
  have t3 : 0<D.s.h := Nat.mul_pos hr.out.pos D.s.Lpos
  have y : D.aux Y ≤ 2*(D.q:ℝ) := W_two _ h
  have e : 0 ≤ D.test x Y := mul_nonneg (by positivity) (prob_nn _)
  rw [paid,Scheme.charge,if_pos (mem_filter.mp s).2.1,div_mul_eq_mul_div,mul_div_assoc]
  apply (mul_le_mul (mul_le_mul y (step_price D u g) e (by positivity)) (orbit_loss D s)
    (div_nonneg (by positivity) (Nat.cast_nonneg (D.images x).card)) (by positivity)).trans
  unfold coeff Count.cost
  exact le_of_eq (by field_simp;ring)

end
end Heal.Split.Large

/-! ## VectorSum -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


lemma inj_sum {α β : Type} {s : Finset α} {t : Finset β} {v : α → ℝ} {w : β → ℝ}
    (nn : ∀ b, 0 ≤ w b) (f : (x : α) → x ∈ s → β)
    (mem : ∀ x h, f x h ∈ t)
    (inj : ∀ x h y k, f x h = f y k → x = y)
    (le : ∀ x h, v x ≤ w (f x h)) :
    ∑ x ∈ s, v x ≤ ∑ y ∈ t, w y := by
  let g : ↥s → β := fun x => f x.val x.property
  have a : Function.Injective g := fun x y h => Subtype.ext (inj _ _ _ _ h)
  have b : univ.image g ⊆ t := by
    intro y i
    obtain ⟨x,_,rfl⟩ := mem_image.mp i
    exact mem x.val x.property
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg b (fun i _ _ => nn i))
  rw [sum_image a.injOn,← sum_attach]
  exact sum_le_sum (s:=s.attach) (fun x _ => le _ x.property)

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def vecCharge (n : V) (k : Fin 3) (p : V × V) := coeff D n k * Count.cost p.2

lemma charge_nn_vec (n : V) (k : Fin 3) (p : V × V) : 0 ≤ vecCharge D n k p :=
  mul_nonneg (coeff_nn D n k) (Count.cost_nonneg _)

def pairs (n : V) := box (2*D.N) ×ˢ offsets (radius D n)

lemma embed_pair (x : D.Sources) (n : V) (i j k : Fin 3) (t : support3 n) :
    ∑ Y ∈ seq D x n i j k, paid D x Y ≤ ∑ p ∈ pairs D n, vecCharge D n k p := by
  choose z u v using fun Y (h : Y ∈ seq D x n i j k) => seq_step D h
  apply inj_sum (charge_nn_vec D n k) (fun Y h => (Y j,z Y h))
  · intro Y h
    have y := (listC_props D (mem_filter.mp h).1).2.1
    exact mem_product.mpr ⟨mem_box.mpr (in_range ((base_box D y).1 j)),u Y h⟩
  · intro Y h Z g e
    obtain ⟨_,a,b,c,_⟩ := mem_filter.mp h
    obtain ⟨l,q⟩ := Prod.mk.inj e
    have w := v Y h
    rw [q] at w
    exact step_inj a b c l w (v Z g)
  exact fun Y h => one_segment D t h (v Y h)

def segmentConstant : ℝ := 216 * (808 * 4^8) * (72 * 8^2)
def overhead := segmentConstant * (D.N:ℝ)^6 * D.s.h^2 * D.q
lemma overhead_nn : 0 ≤ overhead D := by unfold overhead segmentConstant;positivity

def invBand (n : V) (k : Fin 3) : ℝ := 1/((ht n:ℝ)^2 * (coords n k).natAbs)
lemma inv_nn (n : V) (k : Fin 3) : 0 ≤ invBand n k := by unfold invBand;positivity

lemma vector_total (n : V) (k : Fin 3) (t : support3 n) :
    ∑ p ∈ pairs D n, vecCharge D n k p ≤ overhead D * invBand n k := by
  have p : 0<D.N := by have g : 2≤D.N := (box_lower D.u).2;omega
  have q := ht_pos.mpr (show n≠Count.zero from fun y => t.1 (congrArg Col.a y))
  have y := (coord_abs t k).1
  have h : 0<D.s.h := Nat.mul_pos hr.out.pos D.s.Lpos
  have v : (↑(box (2*D.N)).card:ℝ) ≤ 216*(D.N:ℝ)^3 := by
    have w := card_small (S:=box (2*D.N)) (R:=2*D.N) (by omega) (fun _ g => mem_box.mp g)
    exact_mod_cast w.trans_eq (by ring : 27*(2*D.N)^3=216*D.N^3)
  unfold pairs vecCharge
  rw [sum_product]
  simp only [← mul_sum,sum_const,nsmul_eq_mul]
  rw [mul_left_comm]
  have g := offsets_sum (radius_nn D n)
  apply (mul_le_mul v (mul_le_mul_of_nonneg_left g (coeff_nn D n k))
    (mul_nonneg (coeff_nn D n k) (sum_nonneg (fun z _ => Count.cost_nonneg z))) (by positivity)).trans
  unfold overhead segmentConstant coeff radius invBand
  exact le_of_eq (by field_simp;ring)

end
end Heal.Split.Large

/-! ## RecipF -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


def stair (h : ℕ) (i : ℕ) : ℝ := 1/((i:ℝ)+h)^2

lemma stair_nn (h i : ℕ) : 0 ≤ stair h i := by unfold stair;positivity

theorem stair_sum (h : ℕ) (p : 0<h) (L : ℕ) :
    ∑ a ∈ range L, stair h a ≤ 2/(h:ℝ) := by
  have v (a : ℕ) : stair h a ≤ 2/((a:ℝ)+h) - 2/(((a+1:ℕ):ℝ)+h) := by
    have t : (1:ℝ) ≤ h := by exact_mod_cast p
    unfold stair
    push_cast
    have b : (0:ℝ) < h := by linarith
    rw [div_sub_div _ _ (by positivity : (a:ℝ)+h ≠ 0) (by positivity : (a:ℝ)+1+h ≠ 0),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1:ℝ) ≤ (a:ℝ)+h := t.trans (le_add_of_nonneg_left (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ (a:ℝ)+h)]
  apply (sum_le_sum (s:=range L) (fun a _ => v a)).trans
  rw [sum_range_sub' (fun a : ℕ => 2/((a:ℝ)+h))]
  simpa only [Nat.cast_zero,zero_add] using (sub_le_self (2/(((0:ℕ):ℝ)+h))
    (show 0 ≤ 2/((L:ℝ)+h) by positivity))

def signed (x : ℤ) := (x.natAbs,decide (0 ≤ x))
lemma signed_inj : Function.Injective signed := by
  intro x y e
  simp only [signed,Prod.mk.injEq,decide_eq_decide] at e
  omega

end
end Heal.Split.Large

/-! ## TwoIndex -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


abbrev DataPair := ℕ × ℕ × (Bool × Bool)

def budget (q : ℕ) (p : DataPair) : ℝ := 4 / ((q*(p.1+1):ℕ):ℝ) * stair (q*(p.1+1)) p.2.1

lemma budget_nn (q : ℕ) (p : DataPair) : 0 ≤ budget q p :=
  mul_nonneg (by positivity : 0 ≤ 4/((q*(p.1+1):ℕ):ℝ)) (stair_nn _ _)

def sequence (L : ℕ) : Finset DataPair := range L ×ˢ range L ×ˢ univ

theorem budget_sum {q : ℕ} (t : 0<q) (L : ℕ) :
    ∑ p ∈ sequence L, budget q p ≤ 64/(q:ℝ)^2 := by
  have v (b : ℕ) :
      ∑ w ∈ range L ×ˢ (univ : Finset (Bool × Bool)), budget q (b,w) ≤
        32/(q:ℝ)^2 * stair 1 b := by
    have e : 0 < q*(b+1) := by positivity
    rw [sum_product]
    simp only [budget,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,
      ← mul_sum]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (stair_sum _ e L)
      (by positivity)) (by positivity)).trans
    unfold stair
    push_cast
    exact le_of_eq (by field_simp;ring)
  rw [sequence,sum_product]
  apply (sum_le_sum (fun b _ => v b)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (stair_sum 1 (by decide) L)
    (by positivity : 0 ≤ (32:ℝ)/(q:ℝ)^2)).trans_eq (by push_cast;ring)

def codeN (q : ℕ) (i k : Fin 3) (n : V) : DataPair :=
  ((coords n k).natAbs/q-1,(coords n i).natAbs,(signed (coords n i)).2,(signed (coords n k)).2)

def multipleK (q : ℕ) (k : Fin 3) (n : V) := (q:ℤ) ∣ coords n k

lemma value_code {q : ℕ} {k : Fin 3} {n : V} (i : Fin 3) (d : multipleK q k n)
    (t : support3 n) : q*((codeN q i k n).1+1) = (coords n k).natAbs := by
  have e : q ∣ (coords n k).natAbs := by
    have v := Int.natAbs_dvd_natAbs.mpr d
    rwa [Int.natAbs_natCast] at v
  have a := Nat.mul_div_cancel' e
  have g := (coord_abs t k).1
  have l : 0 < (coords n k).natAbs/q := by
    by_contra! k
    rw [Nat.eq_zero_of_le_zero k,mul_zero] at a
    omega
  simp only [codeN,Nat.sub_add_cancel l,a]

end
end Heal.Split.Large

/-! ## BoundK -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


lemma two_values {i j k : Fin 3} {n z : V} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (s : sigma n = 0) (t : sigma z = 0) (l : coords n i = coords z i)
    (m : coords n k = coords z k) : n=z := by
  have u := (three (coords n) a b c).trans s
  have v := (three (coords z) a b c).trans t
  have e : coords n j = coords z j := by omega
  apply coords.injective
  funext y
  have g : y=i ∨ y=j ∨ y=k := by omega
  rcases g with rfl|rfl|rfl <;> assumption

lemma codeN_inj {q : ℕ} {i j k : Fin 3} {n z : V}
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (s : sigma n = 0) (t : sigma z = 0) (g : support3 n) (w : support3 z)
    (l : multipleK q k n) (m : multipleK q k z) (h : codeN q i k n = codeN q i k z) : n=z := by
  have r : (coords n k).natAbs = (coords z k).natAbs := by
    rw [← value_code i l g,← value_code i m w,h]
  apply two_values a b c s t
  · exact signed_inj (Prod.ext (congrArg (fun p => p.2.1) h) (congrArg (fun p => p.2.2.1) h))
  exact signed_inj (Prod.ext r (congrArg (fun p => p.2.2.2) h))

lemma codeN_le {q : ℕ} {i k : Fin 3} {n : V} (g : support3 n)
    (l : multipleK q k n) : invBand n k ≤ budget q (codeN q i k n) := by
  have a := (coord_abs g i).2
  have b := coord_abs g k
  have h : (0:ℝ) < (coords n k).natAbs := by exact_mod_cast b.1
  have u : (0:ℝ) < ht n := by exact_mod_cast b.1.trans_le b.2
  have d : ((coords n i).natAbs:ℝ)+(coords n k).natAbs ≤ 2*(ht n:ℝ) := by
    exact_mod_cast (by omega : (coords n i).natAbs+(coords n k).natAbs ≤ 2*ht n)
  have e := pow_le_pow_left₀ (by positivity) d 2
  unfold budget stair invBand
  rw [value_code i l g]
  change 1/((ht n:ℝ)^2*(coords n k).natAbs) ≤ 4/((coords n k).natAbs:ℝ) *
    (1/(((coords n i).natAbs:ℝ)+(coords n k).natAbs)^2)
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (show _ ≤ _ from by nlinarith [mul_le_mul_of_nonneg_left e h.le])

theorem reciprocal {q R : ℕ} (p : 0<q) (k : Fin 3) {T : Finset V}
    (u : ∀ n ∈ T, ht n ≤ R) (s : ∀ n ∈ T, sigma n=0) (t : ∀ n ∈ T, support3 n)
    (l : ∀ n ∈ T, multipleK q k n) :
    ∑ n ∈ T, invBand n k ≤ 64/(q:ℝ)^2 := by
  obtain ⟨i,b,_⟩ := remaining (i:=k) (j:=k)
  obtain ⟨j,a,c⟩ := remaining (i:=i) (j:=k)
  apply le_trans _ (budget_sum p (R+1))
  apply inj_sum (budget_nn q) (fun n _ => codeN q i k n)
  · intro n h
    have v := u n h
    have g := (coord_abs (t n h) i).2
    have y := (coord_abs (t n h) k).2
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_range.mpr ?_,mem_univ _⟩⟩
    · exact Nat.lt_succ_of_le ((Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (y.trans v)))
    exact Nat.lt_succ_of_le (g.trans v)
  · exact fun n h z f => codeN_inj a b.symm c.symm (s n h) (s z f) (t n h) (t z f) (l n h) (l z f)
  exact fun n h => codeN_le (t n h) (l n h)

end
end Heal.Split.Large

/-! ## IndexTotal -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def seqCost (x : D.Sources) (n : V) (i j k : Fin 3) :=
  ∑ Y ∈ seq D x n i j k, paid D x Y

lemma split_cap (x : D.Sources) (n : V) :
    capCost D x n ≤ ∑ i, ∑ j, ∑ k, seqCost D x n i j k := by
  let U := fun i : Fin 3 => univ.biUnion (fun j => univ.biUnion (seq D x n i j))
  have t : listC D x n ⊆ univ.biUnion U := by
    intro Y h
    obtain ⟨i,j,k,g⟩ := seq_cases D h
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,
      mem_biUnion.mpr ⟨k,mem_univ _,g⟩⟩⟩
  apply (sum_le_sum_of_subset_of_nonneg t (fun Y _ _ => paid_nn D x Y)).trans
  apply (union_cost (paid_nn D x)).trans
  apply sum_le_sum
  intro i _
  apply (union_cost (A:=fun j => univ.biUnion (seq D x n i j)) (paid_nn D x)).trans
  exact sum_le_sum fun j _ => union_cost (paid_nn D x)

lemma seq_total (x : D.Sources) (i j k : Fin 3) :
    ∑ n ∈ candidates D x, seqCost D x n i j k ≤ overhead D * (64/(D.q:ℝ)^2) := by
  let T := (candidates D x).filter (fun n => (seq D x n i j k).Nonempty)
  have y : ∑ n ∈ candidates D x, seqCost D x n i j k = ∑ n ∈ T, seqCost D x n i j k := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n l e
    have v : seq D x n i j k = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun u => e (mem_filter.mpr ⟨l,u⟩))
    rw [seqCost,v,sum_empty]
  have t (n) (h : n ∈ T) : support3 n := (mem_filter.mp (mem_filter.mp h).1).2.2.1
  have u (n) (h : n ∈ T) : sigma n = 0 ∧ multipleK D.q k n := by
    obtain ⟨Y,v⟩ := (mem_filter.mp h).2
    obtain ⟨a,_,_,_,_,e⟩ := mem_filter.mp v
    exact ⟨(listC_props D a).1.2,e⟩
  have z := reciprocal (R:=8*D.N^2) D.prime.pos k
    (fun _ h => mem_box.mp (mem_filter.mp (mem_filter.mp h).1).1)
    (fun _ h => (u _ h).1) t (fun _ h => (u _ h).2)
  rw [y]
  apply le_trans _ (mul_le_mul_of_nonneg_left z (overhead_nn D))
  rw [mul_sum]
  exact sum_le_sum fun n h => (embed_pair D x n i j k (t n h)).trans (vector_total D n k (t n h))

lemma commute {α β γ δ : Type} (T : Finset α) (S : Finset β) (U : Finset γ) (V : Finset δ)
    (f : α → β → γ → δ → ℝ) :
    ∑ a ∈ T, ∑ b ∈ S, ∑ c ∈ U, ∑ d ∈ V, f a b c d =
      ∑ b ∈ S, ∑ c ∈ U, ∑ d ∈ V, ∑ a ∈ T, f a b c d := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def directConstant := 27*64*segmentConstant
def directBound := directConstant * (D.N:ℝ)^6 * D.s.h^2 / D.q

lemma direct_nn : 0 ≤ directBound D := by unfold directBound directConstant segmentConstant;positivity

theorem direct (x : D.Sources) :
    ∑ n ∈ candidates D x, capCost D x n ≤ directBound D := by
  have h := D.prime.pos
  apply (sum_le_sum (s:=candidates D x) (fun n _ => split_cap D x n)).trans
  rw [commute]
  apply (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => sum_le_sum (s:=univ) (fun k _ => seq_total D x i j k)))).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold directBound overhead directConstant
  exact le_of_eq (by field_simp;ring)

end
end Heal.Split.Large

/-! ## Aligned -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def supportSize := D.S.card^2*D.s.F

lemma support_size :
    (univ.filter (identical D)).card ≤ supportSize D := by
  let f : ↥(univ.filter (identical D)) → D.s.Key D.S := fun x => x.val 0
  have t : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    funext i
    exact ((mem_filter.mp x.property).2 i 0).trans (e.trans ((mem_filter.mp y.property).2 0 i))
  have h := Fintype.card_le_of_injective f t
  rw [Fintype.card_coe] at h
  simpa only [Params.Key,Fintype.card_prod,Fintype.card_coe,Params.card_word,supportSize,pow_two]
    using h

lemma diagonal :
    aligned D ≤ (supportSize D:ℝ) * directBound D := by
  let T := univ.filter (identical D)
  have y : aligned D = ∑ x ∈ T, ∑ n ∈ candidates D x, capCost D x n := by
    symm
    apply sum_subset (subset_univ T)
    intro x _ h
    have z : ¬ identical D x := fun w => h (mem_filter.mpr ⟨mem_univ _,w⟩)
    exact sum_eq_zero fun n _ => by
      rw [capCost,listC,if_neg (show ¬specialCase D x n from fun w => z w.1),sum_empty]
  rw [y]
  apply (sum_le_sum (s:=T) (fun x _ => direct D x)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_size D) (direct_nn D)

def sizeConstant : ℕ := 23040^14*180^4

lemma sizes_align :
    r^2*D.s.h^2 ≤ sizeConstant * D.q * (supportSize D)^2 := by
  have e : D.s.h ≤ 23040^7 * r^18 * D.s.F := by
    apply D.u.modulus.2.trans_eq
    rw [D.u.volume]
    ring
  have a : r ≤ 180 * D.S.card := by have := D.d;have := D.s.large;omega
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 2)).trans
  calc
    _ = 23040^14 * D.s.F^2 * (r^34 * r^4) := by ring
    _ ≤ 23040^14 * D.s.F^2 * (D.q * (180 * D.S.card)^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul D.lower.le (Nat.pow_le_pow_left a 4))
    _ = _ := by unfold sizeConstant supportSize;ring

def exactConstant := directConstant * sizeConstant

lemma exact_pos : 0 < exactConstant := by
  unfold exactConstant directConstant segmentConstant sizeConstant
  positivity

theorem aligned_bound : (r:ℝ)^2 * aligned D ≤ exactConstant*(D.N:ℝ)^6*D.size := by
  have p := D.prime.pos
  have a : (r:ℝ)^2 * (D.s.h:ℝ)^2 ≤ (sizeConstant:ℝ) * D.q * (supportSize D:ℝ)^2 := by
    exact_mod_cast sizes_align D
  apply (mul_le_mul_of_nonneg_left (diagonal D) (sq_nonneg (r:ℝ))).trans
  have u : 0 ≤ directConstant := by unfold directConstant segmentConstant;positivity
  have v : (D.size:ℝ) = (supportSize D:ℝ)^3 := by
    exact Nat.cast_pow (supportSize D) 3
  rw [v]
  unfold exactConstant directBound
  calc
    _ = directConstant * (D.N:ℝ)^6 * supportSize D / D.q * ((r:ℝ)^2 * D.s.h^2) := by ring
    _ ≤ directConstant * (D.N:ℝ)^6 * supportSize D / D.q *
      ((sizeConstant:ℝ) * D.q * (supportSize D:ℝ)^2) := mul_le_mul_of_nonneg_left a (by positivity)
    _ = _ := by field_simp;ring

end
end Heal.Split.Large

/-! ## OneInput -/

namespace Heal.Split.Large
open Finset Action Count Sample DivMean
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def NormalCost (C : ℝ) := (r:ℝ)^2 * incidence D ≤ C * D.size
def NormalSupply := ∃ C : ℝ, 0<C ∧ ∃ r₀ : ℕ,
  ∀ r : ℕ, r₀ ≤ r → ∀ h : Fact r.Prime, r%3 = 1 →
    ∃ D : @Scheme r h, NormalCost D C

theorem singular {A : ℝ} (u : NormalCost D A) :
    D.SingularCost (fullConstant + (bound*A+exactConstant)) := by
  have a := bound_pos
  have b := (mul_le_mul_of_nonneg_left (collect D) (sq_nonneg (r:ℝ)))
  rw [mul_add,mul_left_comm] at b
  have c := b.trans (add_le_add (mul_le_mul_of_nonneg_left u (by positivity :
    0≤bound*(D.N:ℝ)^6)) (aligned_bound D))
  rw [Scheme.SingularCost,decompose,mul_add]
  exact (add_le_add (covered_total D) c).trans_eq (by ring)

theorem from_normals (t : NormalSupply) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Select.Config n (K * Select.target n) := by
  obtain ⟨A,u,r₀,l⟩ := t
  apply from_costs
  refine ⟨A,exactConstant,u,exact_pos,r₀,?_⟩
  intro r g h j
  obtain ⟨D,b⟩ := l r g h j
  exact ⟨D,b,aligned_bound D⟩

end
end Heal.Split.Large

/-! ## Mask -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {p : ℕ} [hp : Fact p.Prime] {i j k : Fin 3}

def forced (X : Frame (ZMod p)) (i j k : Fin 3) :=
  parallel (X i) (X j) ∧ ¬parallel (X i) (X k)

lemma perm_rel {X : Frame (ZMod p)} {n : V} (a : i≠j) (b : i≠k) (c : j≠k)
    (g : mult X (cast p n) = ⟨0,0,0⟩) (v : Col (ZMod p)) :
    dot v (X i)*(coords n i:ZMod p) + dot v (X j)*(coords n j:ZMod p) +
      dot v (X k)*(coords n k:ZMod p) = 0 :=
  (three (fun t => dot v (X t)*(coords n t:ZMod p)) a b c).trans (rel g v)

lemma forced_zero {X : Frame (ZMod p)} {n : V} (a : i≠j) (b : i≠k) (c : j≠k)
    (u : X i ≠ ⟨0,0,0⟩) (g : mult X (cast p n) = ⟨0,0,0⟩)
    (h : forced X i j k) : (p:ℤ) ∣ coords n k := by
  obtain ⟨z,r⟩ := finish_pair h.2
  have t : det ![X i,X k,z] ≠ 0 := by rw [r];exact one_ne_zero
  obtain ⟨v,m,e,_⟩ := interpolate t 0 1 0
  have l := line_zero u h.1 m
  have y := perm_rel a b c g v
  rw [m,l,e,zero_mul,zero_mul,one_mul,zero_add,zero_add] at y
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp y

lemma one_rank {X : Frame (ZMod p)} (a : i≠j) (b : i≠k) (c : j≠k)
    (u : X i ≠ ⟨0,0,0⟩) (v : parallel (X i) (X j)) (w : parallel (X i) (X k)) :
    OneRank X := by
  have t (l : Fin 3) : ∃ y, X l = scaleCol y (X i) := by
    apply proportional u
    have r : l=i ∨ l=j ∨ l=k := by omega
    rcases r with rfl|rfl|rfl
    · exact parallel_self _
    · exact v
    exact w
  have s (l : Fin 3) : parallel (X 0) (X l) := by
    obtain ⟨r,h⟩ := t 0
    obtain ⟨y,e⟩ := t l
    rw [h,e]
    unfold parallel dep scaleCol
    exact ⟨⟨by ring,by ring⟩,by ring⟩
  exact ⟨s 1,s 2⟩

lemma reconstruct {X : Frame (ZMod p)} {n m : V} (a : i≠j) (b : i≠k) (c : j≠k)
    (u : X i ≠ ⟨0,0,0⟩) (g : mult X (cast p n) = ⟨0,0,0⟩)
    (h : mult X (cast p m) = ⟨0,0,0⟩)
    (v : coords n k = coords m k)
    (w : parallel (X i) (X j) → (coords n j:ZMod p)=coords m j) :
    (coords n i:ZMod p)=coords m i ∧ (coords n j:ZMod p)=coords m j := by
  by_cases f : parallel (X i) (X j)
  · obtain ⟨y,e⟩ := first_pair u
    obtain ⟨z,t⟩ := finish_pair e
    obtain ⟨x,l,_⟩ := interpolate (by rw [t];exact one_ne_zero : det ![X i,y,z] ≠ 0) 1 0 0
    have d := perm_rel a b c g x
    have s := perm_rel a b c h x
    rw [v,w f,l,one_mul] at d
    rw [l,one_mul] at s
    exact ⟨by linear_combination d-s,w f⟩
  exact two_coord f (fun x => (perm_rel a b c g x)) (fun x => by rw [v];exact perm_rel a b c h x)

end
end Heal.Split.Ex

/-! ## ProductCut -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (s : Params r)

def mask (P : Place → Prop) := ∏ l, if P l then place s l else 1

omit hr in
lemma mask_dvd (P : Place → Prop) : mask s P ∣ s.h := by
  rw [mask,← place_prod]
  apply prod_dvd_prod_of_dvd
  intro l _
  split <;> simp

lemma mask_pos (P : Place → Prop) : 0 < mask s P :=
  prod_pos fun j _ => by split;exact (primePlace s j).out.pos;exact one_pos

omit hr in
lemma mem_dvd {P : Place → Prop} {l : Place} (v : P l) : place s l ∣ mask s P := by
  have t := dvd_prod_of_mem (fun j => if P j then place s j else 1) (mem_univ l)
  simpa only [if_pos v] using t

lemma mask_divides {P : Place → Prop} {x : ℤ}
    (h : ∀ j, P j → (place s j:ℤ) ∣ x) : (mask s P:ℤ) ∣ x := by
  let f := fun j => if P j then place s j else 1
  have d (j) : f j ∣ place s j := by unfold f;split <;> simp
  have v (i j : Place) (l : i≠j) : Nat.Coprime (f i) (f j) :=
    (((Nat.coprime_primes (primePlace s i).out (primePlace s j).out).mpr
      ((distinct s).ne l)).of_dvd_left (d i)).of_dvd_right (d j)
  rw [mask,Nat.cast_prod]
  apply Fintype.prod_dvd_of_coprime (fun i j t => (v i j t).isCoprime)
  intro j
  unfold f
  split
  · exact h j (by assumption)
  simp

def isPair (X : Mat) (i j : Fin 3) (l : Place) :=
  parallel (cast (place s l) (X i)) (cast (place s l) (X j))
def isForced (X : Mat) (i j k : Fin 3) (l : Place) :=
  forced (modFrame (place s l) X) i j k
def pairMod (X : Mat) (i j : Fin 3) := mask s (isPair s X i j)
def outsideMod (X : Mat) (i j k : Fin 3) := mask s (isForced s X i j k)

variable {X : Mat} {i j k : Fin 3}

lemma mod_le (a : i≠j) (b : i≠k) (c : j≠k)
    (u : ∀ l, cast (place s l) (X i) ≠ ⟨0,0,0⟩) :
    pairMod s X i j ≤ s.D₂ X * outsideMod s X i j k := by
  rw [pairMod,outsideMod,mask,mask,D₂_prod,← prod_mul_distrib]
  apply prod_le_prod'
  intro l _
  have p := (primePlace s l).out.pos
  by_cases h : isForced s X i j k l
  · rw [if_pos h]
    unfold rankWeight
    split_ifs <;> first | omega | exact Nat.le_mul_of_pos_left _ p | exact (Nat.mul_pos p p)
  rw [if_neg h,mul_one]
  by_cases v : isPair s X i j l
  · have w : parallel (cast (place s l) (X i)) (cast (place s l) (X k)) :=
      Classical.byContradiction fun e => h ⟨v,e⟩
    have t := one_rank (X:=modFrame (place s l) X) a b c (u l) v w
    exact (if_pos v).le.trans_eq (if_pos t).symm
  rw [if_neg v]
  unfold rankWeight
  split <;> omega

lemma outside_div {n : V} (a : i≠j) (b : i≠k) (c : j≠k)
    (u : ∀ l, cast (place s l) (X i) ≠ ⟨0,0,0⟩) (h : fits s X n) :
    (outsideMod s X i j k:ℤ) ∣ coords n k :=
  mask_divides s fun j v => forced_zero a b c (u j) (mem_filter.mp (local_mem s h j)).2 v

end
end Heal.Split.Ex

/-! ## ClassesF -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) {X : Mat} {i j k : Fin 3}

lemma merge {x y : ℤ} (u : ∀ l, (x:ZMod (place s l))=y) : (x:ZMod s.h)=y := by
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub] at u ⊢
  exact s.hdvd.mpr ⟨u none,fun l => u (some l)⟩

lemma recover_class {x y : ℤ} (h : (x:ZMod (pairMod s X i j))=y)
    (l : Place) (v : isPair s X i j l) : (x:ZMod (place s l))=y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  exact dvd_trans (show (place s l:ℤ) ∣ pairMod s X i j by exact_mod_cast mem_dvd s v) h

lemma reconstruct_crt {n m : V} (a : i≠j) (b : i≠k) (c : j≠k)
    (u : ∀ l, cast (place s l) (X i) ≠ ⟨0,0,0⟩)
    (g : fits s X n) (h : fits s X m)
    (v : coords n k = coords m k)
    (w : (coords n j:ZMod (pairMod s X i j))=coords m j) :
    (coords n i:ZMod s.h)=coords m i ∧ (sigma n:ZMod s.h)=sigma m := by
  have e (l : Place) := reconstruct a b c (u l) (mem_filter.mp (local_mem s g l)).2
    (mem_filter.mp (local_mem s h l)).2 v (recover_class s w l)
  have q := merge s (fun l => (e l).1)
  have t := merge s (fun l => (e l).2)
  have p (z : V) : sigma z = coords z i + coords z j + coords z k := (three (coords z) a b c).symm
  exact ⟨q,by rw [p,p,Int.cast_add,Int.cast_add,Int.cast_add,Int.cast_add,v,q,t]⟩

omit hr in
lemma join_class {q : ℕ} {x y : ℤ} (p : Nat.Coprime q s.h) (a : (q:ℤ) ∣ x)
    (b : (q:ℤ) ∣ y) (g : (x:ZMod s.h)=y) : (x:ZMod (q*s.h))=y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at g ⊢
  rw [Nat.cast_mul]
  exact p.isCoprime.mul_dvd (dvd_sub b a) g

lemma sum_size {n : V} {R : ℕ} (t : ht n ≤ R) : (sigma n).natAbs ≤ 3*R := by
  rw [ht_le] at t
  unfold Large.sigma
  omega

lemma pieces {n m : V} {R q : ℕ} (a : i≠j) (b : i≠k) (c : j≠k)
    (p : Nat.Coprime q s.h) (z : 0<q)
    (u : ∀ l, cast (place s l) (X i) ≠ ⟨0,0,0⟩)
    (g : fits s X n) (h : fits s X m)
    (l : (q:ℤ) ∣ sigma n) (y : (q:ℤ) ∣ sigma m)
    (t : ht n ≤ R) (d : ht m ≤ R) (e : support3 n) (f : support3 m)
    (v : coords n k = coords m k)
    (w : (coords n j:ZMod (pairMod s X i j))=coords m j)
    (o : slice R s.h (coords n i) = slice R s.h (coords m i))
    (r : slice (3*R) (q*s.h) (sigma n) = slice (3*R) (q*s.h) (sigma m)) :
    n=m := by
  have sh : 0<s.h := Nat.mul_pos hr.out.pos s.Lpos
  obtain ⟨t1,t2⟩ := reconstruct_crt s a b c u g h v w
  have x := slice_inj sh ((coord_abs e i).2.trans t) ((coord_abs f i).2.trans d) o t1
  have z := slice_inj (Nat.mul_pos z sh) (sum_size t) (sum_size d) r (join_class s p l y t2)
  have j1 : coords n i + coords n j + coords n k = sigma n := three (coords n) a b c
  have j2 : coords m i + coords m j + coords m k = sigma m := three (coords m) a b c
  apply coords.injective
  funext t
  have r : t=i ∨ t=j ∨ t=k := by omega
  rcases r with rfl|rfl|rfl <;> omega

end
end Heal.Split.Ex

/-! ## CountEx -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


lemma encode_slice {R h : ℕ} {x : ℤ} (t : x.natAbs ≤ R) :
    slice R h x < 2*R/h+1 :=
  Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : (x+R).toNat ≤ 2*R))

def indexS (h : ℕ) (x : ℤ) := (x.natAbs/h - 1,decide (0 ≤ x))

lemma index_mod {h : ℕ} {x : ℤ} (p : 0<x.natAbs) (a : (h:ℤ) ∣ x) :
    h*((indexS h x).1+1) = x.natAbs := by
  have v := Int.natAbs_dvd_natAbs.mpr a
  rw [Int.natAbs_natCast] at v
  have u := Nat.mul_div_cancel' v
  have e : 0<x.natAbs/h := by
    by_contra! k
    rw [Nat.eq_zero_of_le_zero k,mul_zero] at u
    omega
  simp only [indexS,Nat.sub_add_cancel e,u]

lemma index_lt {R h : ℕ} {x : ℤ} (p : 0<x.natAbs) (t : x.natAbs ≤ R)
    (a : (h:ℤ) ∣ x) : (indexS h x).1 < R/h := by
  have u := index_mod p a
  have e : 0 < h := Nat.pos_of_ne_zero (by intro v;rw [v,zero_mul] at u;omega)
  exact Nat.le_div_iff_mul_le e |>.mpr ((mul_comm _ _).trans_le (u.trans_le t))

lemma index_inj {h : ℕ} {x y : ℤ} (p : 0<x.natAbs) (t : 0<y.natAbs)
    (a : (h:ℤ) ∣ x) (b : (h:ℤ) ∣ y) (e : indexS h x = indexS h y) : x=y := by
  have v : x.natAbs = y.natAbs := by rw [← index_mod p a,← index_mod t b,e]
  have g := congrArg Prod.snd e
  exact signed_inj (Prod.ext v g)

variable {r : ℕ} [hr : Fact r.Prime] (s : Params r) {X : Mat} {i j k : Fin 3}

def exRange (R q h d e : ℕ) := ((range (R/(q*d)) ×ˢ (univ : Finset Bool)) ×ˢ range e) ×ˢ
  range (2*R/h+1) ×ˢ range (2*(3*R)/(q*h)+1)

lemma ex_count {R q : ℕ} {T : Finset V} (a : i≠j) (b : i≠k) (c : j≠k)
    (p : Nat.Coprime q s.h) (z : 0<q)
    (u : ∀ l, cast (place s l) (X i) ≠ ⟨0,0,0⟩)
    (g : ∀ n ∈ T, fits s X n) (h : ∀ n ∈ T, ht n ≤ R) (e : ∀ n ∈ T, support3 n)
    (l : ∀ n ∈ T, (q:ℤ) ∣ sigma n) (v : ∀ n ∈ T, multipleK q k n) :
    T.card * q ≤ 2*R * s.D₂ X * ((2*R/s.h+1)*(2*(3*R)/(q*s.h)+1)) := by
  let d := outsideMod s X i j k
  let o := pairMod s X i j
  have _t : 0 < d := mask_pos s _
  have y : 0 < o := mask_pos s _
  letI : NeZero o := ⟨y.ne'⟩
  have w (n) (m : n ∈ T) : ((q*d:ℕ):ℤ) ∣ coords n k := by
    rw [Nat.cast_mul]
    exact (p.of_dvd_right (mask_dvd s _)).isCoprime.mul_dvd (v n m)
      (outside_div s a b c u (g n m))
  let f (n : V) := ((indexS (q*d) (coords n k), (coords n j:ZMod o).val),
    slice R s.h (coords n i),slice (3*R) (q*s.h) (sigma n))
  have m : T.card ≤ (exRange R q s.h d o).card := by
    apply card_le_card_of_injOn f
    · intro n b
      have r := e n b
      have t := h n b
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (index_lt (coord_abs r k).1 ((coord_abs r k).2.trans t) (w n b)),
          mem_univ _⟩,mem_range.mpr (ZMod.val_lt _)⟩,mem_product.mpr
          ⟨mem_range.mpr (encode_slice ((coord_abs r i).2.trans t)),
          mem_range.mpr (encode_slice (sum_size t))⟩⟩
    intro n s' m t' h'
    simp only [f,Prod.mk.injEq] at h'
    have g1 := index_inj (coord_abs (e n s') k).1 (coord_abs (e m t') k).1
      (w n s') (w m t') h'.1.1
    have g2 : (coords n j:ZMod o)=coords m j := ZMod.val_injective _ h'.1.2
    exact pieces s a b c p z u (g n s') (g m t') (l n s') (l m t') (h n s') (h m t')
      (e n s') (e m t') g1 g2 h'.2.1 h'.2.2
  simp only [exRange,card_product,card_range,card_univ,Fintype.card_bool] at m
  let J := (2*R/s.h+1)*(2*(3*R)/(q*s.h)+1)
  have mo : o ≤ s.D₂ X * d := mod_le s a b c u
  apply (Nat.mul_le_mul_right _ m).trans
  calc
    _ ≤ R/(q*d)*2*(s.D₂ X*d)*J*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ mo))
    _ = R/(q*d)*(q*d)*(2*s.D₂ X*J) := by ring
    _ ≤ R*(2*s.D₂ X*J) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = _ := by unfold J;ring

end
end Heal.Split.Ex

/-! ## NonzeroEx -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma first_sum {x : D.Sources} {n : V} (h : fits D.s (D.source x) n) :
    (D.s.P 0:ℤ) ∣ sigma n := by
  have a := component_dvd (values_mod D h 0) 2
  have f (i : Fin 3) : component 2 (values D x 0 i) = 1 :=
    D.s.raw_fixed D.t _ (by decide) _ _
  rw [Fin.sum_univ_three] at a
  simp only [f,mul_one] at a
  exact a

lemma sigma_large {x : D.Sources} {n : V} (g : fits D.s (D.source x) n)
    (l : (D.q:ℤ) ∣ sigma n) (t : sigma n ≠ 0) :
    colors (width r) * D.s.h ≤ ht n := by
  have e := D.s.large
  have c := D.coprime.of_dvd_right (D.s.local_dvd 0)
  have d : ((D.q*D.s.P 0:ℕ):ℤ) ∣ sigma n := by
    rw [Nat.cast_mul]
    exact c.isCoprime.mul_dvd l (first_sum D g)
  have p := Nat.le_of_dvd (Int.natAbs_pos.mpr t) (Int.natAbs_dvd_natAbs.mpr d)
  rw [Int.natAbs_natCast] at p
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  calc
    _ ≤ 3 * (colors (width r) * (r*D.q)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ D.window.le))
    _ = D.q * ((2400*r)*width r^2) := by unfold colors;ring
    _ ≤ D.q * (180*(r*width r)^2) := by
      have b : 2400*r ≤ (180*r)*r := Nat.mul_le_mul_right r (by omega)
      apply Nat.mul_le_mul_left
      exact (Nat.mul_le_mul_right _ b).trans_eq (by ring)
    _ ≤ D.q * D.s.P 0 := Nat.mul_le_mul_left _ (site_large D 0).le
    _ ≤ _ := p.trans (sum_size le_rfl)

lemma q_small : colors (width r) ≤ D.q :=
  (Nat.le_self_pow (by decide : 2≠0) _).trans (colors_small D)

include D in
lemma log_pos : 1 ≤ Real.log r :=
  Select.log_big (by have := D.s.large;omega)

lemma h_le :
    (D.s.h:ℝ) ≤ D.q * ((cut:ℝ)*Real.log r) := by
  have e := (width_bounds D.s.large).2.2.2
  have a : (D.s.h:ℝ) ≤ 23040^7 * r * ((r:ℝ)*width r)^17 := by exact_mod_cast D.u.modulus.2
  have l := log_pos D
  have y : 0 ≤ Real.log r := by linarith
  apply a.trans
  calc
    _ = 23040^7 * (r:ℝ)^18 * (width r:ℝ)^17 := by ring
    _ ≤ 23040^7 * (r:ℝ)^18 * (2^17*((r:ℝ)^16*Real.log r)) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = (r:ℝ)^34*((cut:ℝ)*Real.log r) := by unfold cut;push_cast;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast D.lower.le) (by positivity)

end
end Heal.Split.Ex

/-! ## ExArith -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


lemma div_size (a h : ℕ) :
    (↑(a/h+1):ℝ)*h ≤ (a:ℝ)+h := by
  have y : (a/h+1)*h ≤ a+h := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  exact_mod_cast y

lemma factor_left {R h : ℕ} {G : ℝ} (a : (h:ℝ) ≤ R*G) (g : 1 ≤ G) :
    ((↑(2*R/h+1)):ℝ)*h ≤ 3*R*G := by
  apply (div_size _ _).trans
  push_cast
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg R : (0:ℝ)≤_) g]

lemma factor_right {R h q d : ℕ} {G : ℝ}
    (a : (h:ℝ)*d ≤ R*G) (g : 1 ≤ G) (l : d ≤ q) :
    (↑(2*(3*R)/(q*h)+1):ℝ)*h*d ≤ 7*R*G := by
  have t : (↑(2*(3*R)/(q*h)):ℝ)*h*q ≤ 6*R := by
    have v : (2*(3*R)/(q*h))*h*q ≤ 6*R := by
      rw [mul_assoc,mul_comm h]
      exact (Nat.div_mul_le_self ..).trans_eq (by ring)
    exact_mod_cast v
  have u := (mul_le_mul_of_nonneg_left (show (d:ℝ)≤q by exact_mod_cast l)
    (by positivity : 0 ≤ (↑(2*(3*R)/(q*h)):ℝ)*h)).trans t
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul]
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg R : (0:ℝ)≤_) g]

lemma cube {T R D h q d : ℕ} {G : ℝ}
    (a : (h:ℝ)*d ≤ R*G) (b : (h:ℝ) ≤ R*G) (g : 1 ≤ G) (l : d ≤ q)
    (f : T*q ≤ 2*R*D*((2*R/h+1)*(2*(3*R)/(q*h)+1))) :
    (T:ℝ)*q*h^2*d ≤ 42*D*R^3*G^2 := by
  have e : (T:ℝ)*q ≤ 2*R*D*((↑(2*R/h+1):ℝ)*(↑(2*(3*R)/(q*h)+1):ℝ)) := by exact_mod_cast f
  have y := factor_left b g
  have w := factor_right a g l
  have p : 0≤G := by linarith
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (sq_nonneg (h:ℝ)))
    (Nat.cast_nonneg d)).trans
  apply le_trans _ (le_of_eq (show (2*(R:ℝ)*D)*((3*R*G)*(7*R*G))=42*D*R^3*G^2 by ring))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul y w (by positivity) (by positivity)) (by positivity : 0 ≤ 2*(R:ℝ)*D))

end
end Heal.Split.Ex

/-! ## BandEx -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma every_column (x : D.Sources) (i : Fin 3) (l : Place) :
    cast (place D.s l) (D.source x i) ≠ ⟨0,0,0⟩ := sources_good D (fun _ => x i) l

theorem equation32 {x : D.Sources} {k : Fin 3} {R d : ℕ} {T : Finset V} {G : ℝ}
    (p : 0 < R) (v : T ⊆ candidates D x) (a : ∀ n ∈ T, ht n ≤ R)
    (l : ∀ n ∈ T, R/2 < ht n) (s : ∀ n ∈ T, (D.q:ℤ) ∣ sigma n)
    (u : ∀ n ∈ T, multipleK D.q k n)
    (w : ∀ n ∈ T, (D.s.h:ℝ)*d ≤ ht n*G) (g : 1 ≤ G) (b : d ≤ D.q) (t : 0<d) :
    (∑ n ∈ T, factorH D.s n) * D.q * d ≤ 336*D.s.D₂ (D.source x)*G^2 := by
  rcases eq_empty_or_nonempty T with rfl|⟨m,y⟩
  · rw [sum_empty,zero_mul,zero_mul];positivity
  obtain ⟨i,r',_⟩ := remaining (i:=k) (j:=k)
  obtain ⟨j,b',c⟩ := remaining (i:=i) (j:=k)
  have h := ex_count D.s b' r'.symm c.symm D.coprime D.prime.pos (every_column D x i)
    (fun _ z => (mem_filter.mp (v z)).2.2.2.1) a
    (fun _ z => (mem_filter.mp (v z)).2.2.1) s u
  have z := (w m y).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast a m y : (ht m:ℝ) ≤ R) (by linarith : 0≤G))
  have f := (le_mul_of_one_le_right (Nat.cast_nonneg D.s.h : (0:ℝ)≤_)
    (by exact_mod_cast t : (1:ℝ) ≤ d)).trans z
  have e := cube z f g b h
  have j (n : V) (m : n ∈ T) : factorH D.s n ≤ (D.s.h:ℝ)^2 / ((R:ℝ)/2)^3 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    have y := l n m
    exact_mod_cast (show R ≤ ht n*2 by omega)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sum_le_sum j)
    (Nat.cast_nonneg D.q : (0:ℝ)≤_)) (Nat.cast_nonneg d : (0:ℝ)≤_)).trans
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
  exact (le_of_eq (by ring)).trans (e.trans_eq (by ring))

end
end Heal.Split.Ex

/-! ## DyadicEx -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


lemma dyadic {w : V → ℝ} {C : ℝ} (p : 0 ≤ C) {T : Finset V}
    (z : ∀ n ∈ T, 0 < ht n)
    (v : ∀ R : ℕ, 0 < R → ∀ S : Finset V, S ⊆ T → (∀ n ∈ S, ht n ≤ R) →
      (∀ n ∈ S, R/2 < ht n) → ∑ n ∈ S, w n ≤ C)
    (R : ℕ) (a : ∀ n ∈ T, ht n ≤ R) :
    ∑ n ∈ T, w n ≤ 2*C*(1+Real.log R) := by
  induction R using Nat.strong_induction_on generalizing T with
  | h R ih =>
    have g : 0 ≤ Real.log R := by
      by_cases e : R=0
      · simp [e]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
    rcases eq_empty_or_nonempty T with e|⟨m,l⟩
    · rw [e,sum_empty];positivity
    have t := (z m l).trans_le (a m l)
    let U := T.filter (fun n => ht n ≤ R/2)
    let W := T.filter (fun n => ¬ ht n ≤ R/2)
    have u : U ⊆ T := filter_subset _ _
    have b : W ⊆ T := filter_subset _ _
    have y := v R t W b (fun _ l => a _ (b l)) (fun _ l => lt_of_not_ge (mem_filter.mp l).2)
    by_cases k : 0 < R/2
    · rw [← sum_filter_add_sum_filter_not T (fun n => ht n ≤ R/2)]
      apply (add_le_add (ih _ (by omega : R/2 < R) (T:=U)
        (fun _ h => z _ (u h)) (fun L h S f => v L h S (f.trans u))
        (fun _ h => (mem_filter.mp h).2)) y).trans
      linarith [mul_le_mul_of_nonneg_left (log_halve k) p]
    have e : W = T := filter_true_of_mem fun n h => by have := z n h;omega
    rw [← e]
    exact y.trans (by nlinarith)

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def fee (n : V) := factorH D.s n * (D.q:ℝ) * (colors (width r):ℝ)

def levelCost (x : D.Sources) (G : ℝ) :=
  (672*144) * D.s.D₂ (D.source x) * G^2 * Real.log r

lemma package_bound {k : Fin 3} {x : D.Sources} {T : Finset V} {G : ℝ} {d : ℕ}
    (v : T ⊆ candidates D x)
    (s : ∀ n ∈ T, (D.q:ℤ) ∣ sigma n)
    (u : ∀ n ∈ T, multipleK D.q k n)
    (w : ∀ n ∈ T, (D.s.h:ℝ)*d ≤ ht n*G) (g : 1 ≤ G) (b : d ≤ D.q) (t : 0<d) :
    (∑ n ∈ T, factorH D.s n * D.q * d) ≤ levelCost D x G := by
  have y (R) (a : 0<R) (S : Finset V) (l : S ⊆ T)
      (q : ∀ n ∈ S, ht n ≤ R) (f : ∀ n ∈ S, R/2 < ht n) :
      ∑ n ∈ S, factorH D.s n * D.q * d ≤ 336*D.s.D₂ (D.source x)*G^2 := by
    rw [← sum_mul,← sum_mul]
    exact equation32 D a (l.trans v) q f (fun _ h => s _ (l h)) (fun _ h => u _ (l h))
      (fun _ h => w _ (l h)) g b t
  apply (dyadic (T:=T) (by positivity : (0:ℝ)≤336*D.s.D₂ (D.source x)*G^2)
    (fun _ h => ht_pos.mpr (Count.nonzero (mem_filter.mp (v h)).2.1)) y (8*D.N^2)
    (fun _ l => mem_box.mp (mem_filter.mp (v l)).1)).trans
  exact (mul_le_mul_of_nonneg_left (log_radius D) (by positivity :
    0≤2*(336*(D.s.D₂ (D.source x):ℝ)*G^2))).trans_eq (by unfold levelCost;ring)

end
end Heal.Split.Ex

/-! ## ExSplit -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def contributes (x : D.Sources) (n : V) := exNormal D n ∧ ¬ specialCase D x n
def normalFee (x : D.Sources) := ∑ n ∈ candidates D x, factorH D.s n * feeB D x n

def piece (x : D.Sources) (k : Fin 3) :=
  (candidates D x).filter fun n => contributes D x n ∧ multipleK D.q k n

def low (x : D.Sources) := ∃ n ∈ candidates D x,
  Large.sigma n = 0 ∧ ¬identical D x ∧ exNormal D n

def lowRank (x : D.Sources) : ℕ := if low D x then D.s.D₂ (D.source x) else 0

def constant : ℝ := 672*144

lemma fee_nn (n : V) : 0 ≤ fee D n := by unfold fee factorH;positivity

lemma split_fee (x : D.Sources) :
    normalFee D x ≤ ∑ k, ∑ n ∈ piece D x k, fee D n := by
  have y (n) : factorH D.s n * feeB D x n = if contributes D x n then fee D n else 0 := by
    unfold feeB contributes fee
    split <;> ring
  have w : (candidates D x).filter (contributes D x) ⊆ univ.biUnion (piece D x) := by
    intro n h
    obtain ⟨t,c⟩ := mem_filter.mp h
    obtain ⟨k,l⟩ := c.1.2
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨t,c,l⟩⟩
  simp only [normalFee,y,← sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg w (fun n _ _ => fee_nn D n)).trans (union_cost (fee_nn D))

def gain (r : ℕ) := (cut:ℝ)*Real.log r

include D in
lemma gain_large : 1 ≤ gain r := by
  have e : 1 ≤ (cut:ℝ) := by exact_mod_cast (by decide : 1≤cut)
  exact one_le_mul_of_one_le_of_one_le e (log_pos D)

lemma positive_part (x : D.Sources) (k : Fin 3) :
    ∑ n ∈ (piece D x k).filter (fun n => ¬Large.sigma n=0), fee D n ≤
      constant * (DivMean.rankCost D x * Real.log r) := by
  let T := (piece D x k).filter (fun n => ¬Large.sigma n=0)
  have a (n) (h : n ∈ T) := mem_filter.mp (mem_filter.mp h).1
  have t : T ⊆ candidates D x := fun _ h => (a _ h).1
  have l (n) (h : n ∈ T) : (D.q:ℤ) ∣ Large.sigma n := (a _ h).2.1.1.1
  have u (n) (h : n ∈ T) : multipleK D.q k n := (a _ h).2.2
  have v (n) (h : n ∈ T) : (D.s.h:ℝ)*colors (width r) ≤ (ht n:ℝ)*1 := by
    rw [mul_one,mul_comm]
    exact_mod_cast sigma_large D (mem_filter.mp (t h)).2.2.2.1 (l n h) (mem_filter.mp h).2
  have i : 0 ≤ Real.log r := le_trans zero_le_one (log_pos D)
  rcases eq_empty_or_nonempty T with e|⟨m,f⟩
  · change (∑ n ∈ T, fee D n) ≤ _
    rw [e,sum_empty]
    unfold constant DivMean.rankCost
    split <;> positivity
  have j := (mem_filter.mp (t f)).2.2.2.2
  have b := package_bound D t l u v le_rfl (q_small D) (colors_pos D.u.pos)
  rw [DivMean.rankCost,if_pos j]
  exact b.trans_eq (by unfold constant levelCost;ring)

end
end Heal.Split.Ex

/-! ## ExTotal -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def weightedRank (x : D.Sources) :=
  (lowRank D x:ℝ)*gain r^2*Real.log r*colors (width r)

lemma zero_part (x : D.Sources) (k : Fin 3) :
    ∑ n ∈ (piece D x k).filter (fun n => Large.sigma n=0), fee D n ≤
      constant * weightedRank D x := by
  let T := (piece D x k).filter (fun n => Large.sigma n=0)
  have a (n) (h : n ∈ T) := mem_filter.mp (mem_filter.mp h).1
  have t : T ⊆ candidates D x := fun _ h => (a _ h).1
  have l (n) (h : n ∈ T) : (D.q:ℤ) ∣ Large.sigma n := (a _ h).2.1.1.1
  have u (n) (h : n ∈ T) : multipleK D.q k n := (a _ h).2.2
  have z := gain_large D
  have v (n) (h : n ∈ T) : (D.s.h:ℝ)*((1:ℕ):ℝ) ≤ ht n*gain r := by
    rw [Nat.cast_one,mul_one]
    apply (h_le D).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast height_of_div (k:=k) (n:=n) (p:=D.q) (u n h) (mem_filter.mp (t h)).2.2.1) (show 0 ≤ gain r by linarith)
  have i : 0 ≤ Real.log r := le_trans zero_le_one (log_pos D)
  rcases eq_empty_or_nonempty T with e|⟨m,f⟩
  · change (∑ n ∈ T, fee D n) ≤ _
    rw [e,sum_empty]
    unfold constant weightedRank
    positivity
  have j : low D x :=
    ⟨m,t f,(mem_filter.mp f).2,fun w => (a m f).2.1.2 ⟨w,(mem_filter.mp f).2⟩,(a m f).2.1.1⟩
  have b := package_bound D (d:=1) t l u v z D.prime.pos (by decide)
  simp only [Nat.cast_one,mul_one] at b
  change (∑ n ∈ T, fee D n) ≤ _
  unfold fee weightedRank
  rw [← sum_mul,lowRank,if_pos j]
  exact (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (colors (width r)): (0:ℝ)≤_)).trans_eq
    (by unfold constant levelCost;ring)

lemma by_source (x : D.Sources) :
    normalFee D x ≤ 3*constant * (DivMean.rankCost D x * Real.log r + weightedRank D x) := by
  have v (k : Fin 3) : ∑ n ∈ piece D x k, fee D n ≤
      constant*weightedRank D x + constant*(DivMean.rankCost D x * Real.log r) := by
    rw [← sum_filter_add_sum_filter_not (piece D x k) (fun n => Large.sigma n = 0)]
    exact add_le_add (zero_part D x k) (positive_part D x k)
  apply (split_fee D x).trans
  apply (sum_le_sum (s:=univ) (fun k _ => v k)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

def exPart := ∑ x, normalFee D x
def shortPart := ∑ x, ∑ n ∈ candidates D x, factorH D.s n * (10*feeA D x n)

lemma incidence_eq : incidence D = shortPart D + exPart D := by
  simp only [incidence,shortPart,exPart,normalFee,sieve,mul_add,sum_add_distrib]

theorem reduce_ex {A : ℝ} (v : (r:ℝ)^2 * ∑ x, weightedRank D x ≤ A * D.size) :
    (r:ℝ)^2 * exPart D ≤ 3*constant * (DivMean.rankConstant+A) * D.size := by
  have c : 0≤3*constant := by unfold constant;positivity
  have e := sum_le_sum (s:=univ) (fun x _ => by_source D x)
  rw [← mul_sum,sum_add_distrib,← sum_mul] at e
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg (r:ℝ))).trans
  rw [mul_left_comm,mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add (DivMean.singular_rank D) v) c).trans_eq (by ring)

end
end Heal.Split.Ex

/-! ## Nonlinear -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


open DivMean

def divIndex (n d : ℕ) :=
  if h : d ∈ n.divisors then (Fintype.equivFin (↥n.divisors) ⟨d,h⟩).val else 0

lemma div_lt {n d : ℕ} (h : d ∈ n.divisors) : divIndex n d < tau n := by
  rw [divIndex,dif_pos h,tau,← Fintype.card_coe]
  exact Fin.isLt _

lemma div_inj {n d e : ℕ} (h : d ∈ n.divisors) (g : e ∈ n.divisors)
    (a : divIndex n d = divIndex n e) : d=e := by
  rw [divIndex,dif_pos h,divIndex,dif_pos g] at a
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext a))

lemma row_eq {α : Type} {x y : Row α} (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2) : x=y := by
  funext i
  rcases cases3 i with rfl|rfl|rfl <;> assumption

abbrev Six (m : ℕ) := Row (Fin m) × Row (Fin m)
abbrev Four (m : ℕ) := Fin m × Fin m × Fin m × Fin m
variable {m : ℕ} (a b : Fin 3 → Fin m → ℤ)
def deltaX (w : Six m) (i : Fin 3) := a i (w.1 i) - a 0 (w.1 0)
def deltaY (w : Six m) (i : Fin 3) := b i (w.2 i) - b 0 (w.2 0)
def lhs (w : Six m) := deltaX a w 1 * deltaY b w 2
def rhs (w : Six m) := deltaX a w 2 * deltaY b w 1

def record (w : Six m) :=
  ((w.1 0,w.2 0,w.1 1,w.2 2),divIndex (lhs a b w).natAbs (deltaX a w 2).natAbs,
    (signed (deltaX a w 2)).2)

lemma cert {w : Six m} (h : lhs a b w = rhs a b w) (t : lhs a b w ≠ 0) :
    (deltaX a w 2).natAbs ∈ (lhs a b w).natAbs.divisors := by
  exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (h.symm ▸ dvd_mul_right _ _),
    (Int.natAbs_pos.mpr t).ne'⟩

lemma record_inj {w z : Six m} (x : ∀ i, Function.Injective (a i)) (y : ∀ i, Function.Injective (b i))
    (h : lhs a b w = rhs a b w) (t : lhs a b w ≠ 0)
    (g : lhs a b z = rhs a b z) (v : lhs a b z ≠ 0) (e : record a b w = record a b z) : w=z := by
  simp only [record,Prod.mk.injEq] at e
  obtain ⟨⟨i,j,k,l⟩,d,s⟩ := e
  have f : lhs a b w = lhs a b z := by unfold lhs deltaX deltaY;rw [i,j,k,l]
  have r := cert a b h t
  rw [f] at r d
  have u : deltaX a w 2 = deltaX a z 2 :=
    signed_inj (Prod.ext (div_inj r (cert a b g v) d) s)
  have p := h.symm.trans (f.trans g)
  unfold rhs at p
  rw [u] at p
  have q := mul_left_cancel₀ (left_ne_zero_of_mul (g ▸ v)) p
  unfold deltaX at u
  unfold deltaY at q
  rw [i] at u
  rw [j] at q
  exact Prod.ext (row_eq i k (x _ (sub_left_inj.mp u)))
    (row_eq j (y _ (sub_left_inj.mp q)) l)

end
end Heal.Split.Ex

/-! ## ZeroProducts -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {m : ℕ} (a b : Fin 3 → Fin m → ℤ)

lemma small_set {T : Finset (Six m)} (f : Six m → Four m) (e : Set.InjOn f T) :
    T.card ≤ m^4 := by
  apply (card_image_of_injOn e).symm.le.trans
  simpa only [Four,Fintype.card_prod,Fintype.card_fin,show m*(m*(m*m))=m^4 by ring] using
    card_le_univ (T.image f)

lemma input_x {w z : Six m} {i : Fin 3} (x : ∀ i, Function.Injective (a i))
    (e : w.1 0 = z.1 0) (l : deltaX a w i=0) (t : deltaX a z i=0) :
    w.1 i = z.1 i := by
  unfold deltaX at l t
  rw [e] at l
  exact x _ ((sub_eq_zero.mp l).trans (sub_eq_zero.mp t).symm)

lemma input_y {w z : Six m} {i : Fin 3} (y : ∀ i, Function.Injective (b i))
    (e : w.2 0 = z.2 0) (l : deltaY b w i=0) (t : deltaY b z i=0) :
    w.2 i = z.2 i := by
  unfold deltaY at l t
  rw [e] at l
  exact y _ ((sub_eq_zero.mp l).trans (sub_eq_zero.mp t).symm)

def zX (i : Fin 3) := univ.filter (fun w : Six m => deltaX a w i=0)
def zY (i : Fin 3) := univ.filter (fun w : Six m => deltaY b w i=0)

lemma zero_products {T : Finset (Six m)} (x : ∀ i, Function.Injective (a i))
    (y : ∀ i, Function.Injective (b i)) (f : ∀ w ∈ T, lhs a b w=0) (g : ∀ w ∈ T, rhs a b w=0) :
    T.card ≤ 4*m^4 := by
  have u : T ⊆ (zX a 1 ∩ zX a 2) ∪ (zX a 1 ∩ zY b 1) ∪ ((zY b 2 ∩ zX a 2) ∪ (zY b 2 ∩ zY b 1)) := by
    intro w t
    simp only [mem_union,mem_inter,zX,zY,mem_filter,mem_univ,true_and]
    rcases mul_eq_zero.mp (f w t) with l|l <;>
      rcases mul_eq_zero.mp (g w t) with e|e <;> tauto
  have h : (zX a 1 ∩ zX a 2).card ≤ m^4 := by
    apply small_set (fun w => (w.1 0,w.2 0,w.2 1,w.2 2))
    intro w p z q e
    simp only [mem_coe,mem_inter,zX,mem_filter,mem_univ,true_and,Prod.mk.injEq] at p q e
    exact Prod.ext (row_eq e.1 (input_x a x e.1 p.1 q.1) (input_x a x e.1 p.2 q.2))
      (row_eq e.2.1 e.2.2.1 e.2.2.2)
  have l : (zX a 1 ∩ zY b 1).card ≤ m^4 := by
    apply small_set (fun w => (w.1 0,w.2 0,w.1 2,w.2 2))
    intro w p z q e
    simp only [mem_coe,mem_inter,zX,zY,mem_filter,mem_univ,true_and,Prod.mk.injEq] at p q e
    exact Prod.ext (row_eq e.1 (input_x a x e.1 p.1 q.1) e.2.2.1)
      (row_eq e.2.1 (input_y b y e.2.1 p.2 q.2) e.2.2.2)
  have v : (zY b 2 ∩ zX a 2).card ≤ m^4 := by
    apply small_set (fun w => (w.1 0,w.2 0,w.1 1,w.2 1))
    intro w p z q e
    simp only [mem_coe,mem_inter,zX,zY,mem_filter,mem_univ,true_and,Prod.mk.injEq] at p q e
    exact Prod.ext (row_eq e.1 e.2.2.1 (input_x a x e.1 p.2 q.2))
      (row_eq e.2.1 e.2.2.2 (input_y b y e.2.1 p.1 q.1))
  have t : (zY b 2 ∩ zY b 1).card ≤ m^4 := by
    apply small_set (fun w => (w.1 0,w.2 0,w.1 1,w.1 2))
    intro w p z q e
    simp only [mem_coe,mem_inter,zY,mem_filter,mem_univ,true_and,Prod.mk.injEq] at p q e
    exact Prod.ext (row_eq e.1 e.2.2.1 e.2.2.2)
      (row_eq e.2.1 (input_y b y e.2.1 p.2 q.2) (input_y b y e.2.1 p.1 q.1))
  apply (card_le_card u).trans
  exact (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h l))
    ((card_union_le _ _).trans (Nat.add_le_add v t))).trans_eq (by ring))

end
end Heal.Split.Ex

/-! ## FactorLimit -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


open DivMean
variable {m r : ℕ} (a b : Fin 3 → Fin m → ℤ)

def maxTau (r : ℕ) := (range (r^4 + 1)).sup tau
def priceFactor (r : ℕ) := 4+2*maxTau r

lemma price_ge (r : ℕ) : 1 ≤ priceFactor r := by unfold priceFactor;omega

lemma price_limit {k : ℕ} (p : 0<k) (g : 0<r) :
    priceFactor r ^ k ≤ (6*multiplier k)^k * r^4 := by
  have u : (range (r^4+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨n,h,e⟩ := exists_mem_eq_sup (range (r^4+1)) u tau
  have t : maxTau r ^ k ≤ multiplier k ^ k * r^4 := by
    rw [maxTau,e]
    exact (tau_bound p).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp h)))
  have q := pow_pos (mult_pos p) k
  have v := pow_pos g 4
  let B := max 1 (maxTau r)
  have m1 : B^k ≤ multiplier k ^ k * r^4 := by
    unfold B
    rcases max_choice 1 (maxTau r) with j|j
    · rw [j,one_pow]
      exact Nat.mul_pos q v
    rwa [j]
  rw [mul_pow,mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ m1)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by unfold priceFactor B;omega) _

theorem factor_count (x : ∀ i, Function.Injective (a i)) (y : ∀ i, Function.Injective (b i))
    (p : ∀ w, (lhs a b w).natAbs ≤ r^4) :
    (univ.filter fun w => lhs a b w = rhs a b w).card ≤ priceFactor r * m^4 := by
  let T := univ.filter fun w => lhs a b w = rhs a b w
  let Z := T.filter (fun w => lhs a b w = 0)
  let F := T.filter (fun w => ¬lhs a b w = 0)
  have u : Z.card ≤ 4*m^4 := zero_products a b x y
    (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.symm.trans (mem_filter.mp h).2)
  have e (w : Six m) (v : w ∈ F) := (mem_filter.mp (mem_filter.mp v).1).2
  have d : F.card ≤ ((univ : Finset (Four m)) ×ˢ range (maxTau r) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (record a b)
    · intro w h
      have q := div_lt (cert a b (e w h) (mem_filter.mp h).2)
      have s : tau (lhs a b w).natAbs ≤ maxTau r := le_sup (f:=tau)
        (mem_range.mpr (Nat.lt_succ_of_le (p w)))
      exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_range.mpr (q.trans_le s),mem_univ _⟩⟩
    exact fun w h v t => record_inj a b x y (e w h) (mem_filter.mp h).2 (e v t) (mem_filter.mp t).2
  change T.card ≤ _
  have g : Z.card+F.card=T.card := by
    simpa only [Z,F,sum_const,smul_eq_mul,mul_one] using
      sum_filter_add_sum_filter_not T (fun w => lhs a b w = 0) (fun _ => (1:ℕ))
  rw [← g]
  apply (Nat.add_le_add u d).trans
  simp only [card_product,card_range,card_univ,Four,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  unfold priceFactor
  exact le_of_eq (by ring)

end
end Heal.Split.Ex

/-! ## Projected -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r m : ℕ} [hr : Fact r.Prime] (s : Params r) (t : Code r)
    (p : Row (Point (ZMod r))) (j : Site)

def uAxis (i : Fin 3) (d : Fin (s.m j)) :=
  lift (s.localF t j (coord j (p i))).u d
def vAxis (i : Fin 3) (d : Fin (s.m j)) :=
  lift (s.localF t j (coord j (p i))).v d

def projection (w : Row (s.Digit j)) : Six (s.m j) :=
  (fun i => (w i).2.1,fun i => (w i).2.2)

def straight (w : Row (s.Digit j)) :=
  lhs (uAxis s t p j) (vAxis s t p j) (projection s j w) =
  rhs (uAxis s t p j) (vAxis s t p j) (projection s j w)

lemma diff_lifts {x y : ZMod r} {d e : Fin m} :
    |lift x d - lift y e| ≤ (r:ℤ)*m := by
  have a := lift_pos x d
  have b := lift_pos y e
  have u := lift_size x d
  have v := lift_size y e
  rw [abs_of_nonneg a] at u
  rw [abs_of_nonneg b] at v
  rw [abs_le]
  omega

lemma all_terms (d : s.m j ≤ r) (w : Six (s.m j)) :
    (lhs (uAxis s t p j) (vAxis s t p j) w).natAbs ≤ r^4 := by
  have a : |deltaX (uAxis s t p j) w 1| ≤ (r:ℤ)*s.m j := diff_lifts
  have b : |deltaY (vAxis s t p j) w 2| ≤ (r:ℤ)*s.m j := diff_lifts
  rw [← Int.natCast_natAbs,← Nat.cast_mul] at a b
  have c := Nat.mul_le_mul_left r d
  rw [lhs,Int.natAbs_mul]
  exact (Nat.mul_le_mul ((Int.ofNat_le.mp a).trans c) ((Int.ofNat_le.mp b).trans c)).trans_eq (by ring)

lemma straight_count (d : s.m j ≤ r) :
    (univ.filter (straight s t p j)).card * (s.m j)^2 ≤ priceFactor r * s.size j ^3 := by
  let U := univ.filter fun v =>
    lhs (uAxis s t p j) (vAxis s t p j) v = rhs (uAxis s t p j) (vAxis s t p j) v
  let V : Finset (Row (Fin (slots j (s.m j)))) := univ
  have a : U.card ≤ priceFactor r * (s.m j)^4 :=
    factor_count _ _ (fun _ _ _ e => lift_inj _ _ _ e) (fun _ _ _ e => lift_inj _ _ _ e)
      (all_terms s t p j d)
  have e : (univ.filter (straight s t p j)).card ≤ (V ×ˢ U).card := by
    apply card_le_card_of_injOn (fun w => (fun i => (w i).1,projection s j w))
    · intro w h
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
    intro w _ z _ h
    simp only [projection,Prod.mk.injEq] at h
    exact funext fun i => Prod.ext (congrFun h.1 i) (Prod.ext (congrFun h.2.1 i) (congrFun h.2.2 i))
  simp only [V,card_product,card_univ,row_card,Fintype.card_fin] at e
  apply (Nat.mul_le_mul_right _ (e.trans (Nat.mul_le_mul_left _ a))).trans
  exact le_of_eq (by unfold Params.size;ring)

end
end Heal.Split.Ex

/-! ## Straight -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma digits_on_line {x : D.Sources} {n : V} (p : Prim n) (g : fits D.s (D.source x) n)
    (z : sigma n = 0) (j : Site) :
    straight D.s D.t (D.inputs x) j (D.noise x j) := by
  letI : Fact (D.s.P j).Prime := ⟨D.s.prime j⟩
  have y : (cast (D.s.P j) n).a + (cast (D.s.P j) n).u + (cast (D.s.P j) n).v = 0 := by
    have h : n.a+n.u+n.v=0 := z
    simp only [cast,← Int.cast_add,h,Int.cast_zero]
  have e := (rel_parallel y (values_mod D g j) (prim_mod p)).2
  let a := uAxis D.s D.t (D.inputs x) j
  let b := vAxis D.s D.t (D.inputs x) j
  let w := projection D.s j (D.noise x j)
  have k : (deltaX a w 1:ZMod (D.s.P j))*deltaY b w 2 -
      (deltaX a w 2:ZMod (D.s.P j))*deltaY b w 1=0 := by
    simp only [deltaX,deltaY,Int.cast_sub]
    exact e
  apply sub_eq_zero.mp
  exact minor_cast (show |deltaX a w 1| ≤ (r:ℤ)*D.s.m j from diff_lifts)
    (show |deltaX a w 2| ≤ (r:ℤ)*D.s.m j from diff_lifts)
    (show |deltaY b w 1| ≤ (r:ℤ)*D.s.m j from diff_lifts)
    (show |deltaY b w 2| ≤ (r:ℤ)*D.s.m j from diff_lifts) (D.s.minor_bound j) k

end
end Heal.Split.Ex

/-! ## Mark -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)
def both (p : Row (Point (ZMod r))) := Equal3 (xs p) ∧ Equal3 (ys p)

def needed (p : Row (Point (ZMod r))) : ℕ := if both p then 1 else 2

def boost (p : Row (Point (ZMod r))) : ℕ := if both p then r^2 else width r^2

def normalTest (p : Row (Point (ZMod r))) (j : Site) (w : Row (D.s.Digit j)) : ℕ :=
  if straight D.s D.t p j w then 1 else 0

def position (p : Row (Point (ZMod r))) (j : Site) :=
  23041 * D.s.size j ^2 * rate r (width r) (fun i => coord j (p i)) ^ dim j

lemma position_eq (p : Row (Point (ZMod r))) :
    ∏ j, position D p j =
      23041^7 * D.s.F^2 * (rate r (width r) (xs p)^7 * rate r (width r) (ys p)^10) := by
  unfold position
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_const,card_univ,Fintype.card_fin]
  change 23041^7 * D.s.F^2 * _ = _
  congr 1
  rw [prod_seven]
  let a := rate r (width r) (xs p)
  let b := rate r (width r) (ys p)
  change a^2*(a^2*(a^3*(b^2*(b^2*(b^3*b^3))))) = a^7*b^10
  ring

lemma boosted_size (p : Row (Point (ZMod r))) (j : Site) :
    boost p * D.s.size j ≤ (width r)^2 * rate r (width r) (fun i => coord j (p i)) ^ dim j := by
  rw [(D.u.sizes j).1,boost]
  split
  · rename_i h
    have y : Equal3 (fun i => coord j (p i)) := by
      by_cases v : side j=true
      · simp only [coord,if_pos v];exact h.2
      simp only [coord,if_neg v];exact h.1
    rw [rate,if_pos y]
    unfold dim
    split
    · exact (mul_comm _ _).le
    calc
      _ = (r^2*width r^2)*width r := by ring
      _ ≤ (r^2*width r^2)*r := Nat.mul_le_mul_left _ D.u.le
      _ = _ := by ring
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold rate
  split
  · exact D.u.le
  exact le_rfl

theorem boost_test (p : Row (Point (ZMod r))) (j : Site) :
    boost p * (∑ w, normalTest D p j w) ≤ priceFactor r * position D p j := by
  have a := straight_count D.s D.t p j ((D.u.same j).le.trans D.u.le)
  conv at a => lhs;rhs;rw [D.u.same j]
  have q := D.u.pos
  have s := boosted_size D p j
  unfold normalTest
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply le_of_mul_le_mul_right _ (show 0 < width r^2 by positivity)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ a).trans
  apply le_trans _ (show priceFactor r* D.s.size j ^2 *
    (width r^2 * rate r (width r) (fun i => coord j (p i)) ^ dim j)
      ≤ priceFactor r * position D p j * width r^2 from ?_)
  · exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_left _ s)
  unfold position
  apply le_trans _ (le_of_eq (by ring : 23041 * (priceFactor r * D.s.size j^2 *
    (width r^2 * rate r (width r) (fun i => coord j (p i)) ^ dim j)) = _))
  exact Nat.le_mul_of_pos_left _ (by decide)

end
end Heal.Split.Ex

/-! ## Marked -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def restrict (p : Row (Point (ZMod r))) (J : Finset Site) (j : Site) (w : Row (D.s.Digit j)) :=
  if j ∈ J then normalTest D p j w else D.s.fee p j w

def measure (p : Row (Point (ZMod r))) (J : Finset Site) (w : D.s.Noise) :=
  if J.card = needed p then expense (xs p) * ∏ j, restrict D p J j (w j) else 0

lemma local_mark (p : Row (Point (ZMod r))) (J : Finset Site) (j : Site) :
    (if j∈J then boost p else 1) * (∑ w, restrict D p J j w) ≤
      (if j∈J then priceFactor r else 1) * position D p j := by
  by_cases y : j∈J
  · simp only [restrict,if_pos y]
    exact boost_test D p j
  simp only [restrict,if_neg y,one_mul]
  exact D.u.site_rate _ _

lemma mark_prod (p : Row (Point (ZMod r))) (J : Finset Site) :
    boost p ^ J.card * (∑ w : D.s.Noise, ∏ j, restrict D p J j (w j)) ≤
      priceFactor r ^ J.card * (23041^7 * D.s.F^2 *
        (rate r (width r) (xs p)^7 * rate r (width r) (ys p)^10)) := by
  have e := prod_le_prod' (s:=univ) fun j _ => local_mark D p J j
  rw [prod_mul_distrib,prod_mul_distrib,Fintype.prod_sum,position_eq] at e
  have f (n : ℕ) : (∏ j, if j∈J then n else 1) = n^J.card := by
    rw [← prod_filter,show univ.filter (· ∈ J) = J by ext; simp,prod_const]
  rwa [f,f] at e

include D in
lemma mark_size (p : Row (Point (ZMod r))) :
    r^2 * saving (width r) (xs p) (ys p) ≤ boost p ^ needed p := by
  by_cases h : both p
  · simp only [boost,needed,if_pos h,saving,if_neg (show ¬ (Equal3 (xs p) ∧ ¬Equal3 (ys p)) from fun y => y.2 h.2),mul_one,pow_one,le_refl]
  rw [boost,needed,if_neg h,if_neg h]
  have j : saving (width r) (xs p) (ys p) ≤ width r := by
    unfold saving
    split
    · exact le_rfl
    exact D.u.pos
  exact (Nat.mul_le_mul (D.u.grows 2 (by decide)) j).trans_eq (by ring)

end
end Heal.Split.Ex

/-! ## PriceAt -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

theorem marked_total {p : Row (Point (ZMod r))} (J : Finset Site) (q : vand (ys p) = 0) :
    r^2 * ∑ w, measure D p J w ≤
      priceFactor r ^2 * 23041^7 * DivMean.basicCost D.s p := by
  by_cases y : J.card = needed p
  · have e := mark_prod D p J
    have a : J.card ≤ 2 := by rw [y];unfold needed;split <;> decide
    have v := Nat.pow_le_pow_right (price_ge r) a
    have t := D.u.compensate (xs p) (ys p)
    have g := (mark_size D p).trans_eq (congrArg ((boost p) ^ ·) y.symm)
    have f := (Nat.mul_le_mul_right _ g).trans e
    let M := saving (width r) (xs p) (ys p)
    have u : 0<M := by unfold M saving;split;exact D.u.pos;exact one_pos
    simp only [measure,if_pos y,← mul_sum,DivMean.basicCost,show expense (ys p) = premium r (ys p) from if_pos q]
    apply le_of_mul_le_mul_left _ u
    calc
      _ = expense (xs p) * (r^2 * M * ∑ w : D.s.Noise, ∏ j, restrict D p J j (w j)) := by ring
      _ ≤ expense (xs p) * (priceFactor r ^2 *
        (23041^7 * D.s.F^2 * (M * (premium r (ys p) * D.s.F)))) :=
          Nat.mul_le_mul_left _ (f.trans (Nat.mul_le_mul v (Nat.mul_le_mul_left _ t)))
      _ = _ := by ring
  simp only [measure,if_neg y,sum_const_zero,mul_zero,Nat.zero_le]

def totalMarks (p : Row (Point (ZMod r))) (w : D.s.Noise) :=
  if vand (ys p) = 0 then ∑ J, measure D p J w else 0

def rankFactor (r : ℕ) := 2^7 * priceFactor r^2 * 23041^7

theorem over_noise (p : Row (Point (ZMod r))) :
    r^2 * ∑ w, totalMarks D p w ≤ rankFactor r * DivMean.basicCost D.s p := by
  by_cases h : vand (ys p) = 0
  · simp only [totalMarks,if_pos h]
    rw [sum_comm,mul_sum]
    apply (sum_le_sum (s:=univ) (fun J _ => marked_total D J h)).trans
    rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,smul_eq_mul]
    unfold rankFactor
    exact le_of_eq (by ring)
  simp [totalMarks,h]

end
end Heal.Split.Ex

/-! ## MarkChoice -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

theorem mark_choice (x : D.Sources) (v : ¬identical D x) :
    ∃ J : Finset Site, J.card = needed (D.inputs x) ∧
      ∀ j ∈ J, D.s.fee (D.inputs x) j (D.noise x j) = 1 := by
  let p := D.inputs x
  by_cases a : both p
  · have u : ∃ j, ¬Equal3 (D.noise x j) := by
      by_contra! l
      apply v
      have h (i : Fin 3) : x 0 = x i := by
        have y : p 0 = p i := by
          rcases cases3 i with rfl|rfl|rfl
          · rfl
          · exact Prod.ext a.1.1 a.2.1
          exact Prod.ext a.1.2 a.2.2
        refine Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst y))
          (Subtype.ext (congrArg Prod.snd y))) ?_
        funext j
        rcases cases3 i with rfl|rfl|rfl
        · rfl
        · exact (l j).1
        exact (l j).2
      exact fun i k => (h i).symm.trans (h k)
    obtain ⟨j,l⟩ := u
    refine ⟨{j},(card_singleton _).trans (if_pos a).symm,?_⟩
    intro k h
    obtain rfl := mem_singleton.mp h
    exact if_neg fun w => l w.2
  have e : needed p = 2 := if_neg a
  by_cases y : Equal3 (xs p)
  · have t : ¬Equal3 (ys p) := fun q => a ⟨y,q⟩
    refine ⟨{3,4},(by decide : ({3,4}:Finset Site).card=2).trans e.symm,?_⟩
    intro j h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> exact if_neg fun l => t l.1
  refine ⟨{0,1},(by decide : ({0,1}:Finset Site).card=2).trans e.symm,?_⟩
  intro j h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> exact if_neg fun l => y l.1

theorem low_mark (x : D.Sources) :
    lowRank D x ≤ totalMarks D (D.inputs x) (D.noise x) := by
  rw [lowRank]
  split
  · rename_i c
    obtain ⟨n,t,l,v,_⟩ := c
    obtain ⟨_,p,_,h,⟨u,e,f,_⟩,_⟩ := mem_filter.mp t
    obtain ⟨J,y,g⟩ := mark_choice D x v
    rw [totalMarks,if_pos f]
    apply le_trans _ (single_le_sum (f:=fun j => measure D (D.inputs x) j (D.noise x))
      (fun _ _ => Nat.zero_le _) (mem_univ J))
    have w := D.s.charge_le D.a (grids D x) D.t (D.noise x)
    have k : D.s.admitted D.t (D.inputs x) (D.noise x) := u
    rw [Params.charge,if_pos k] at w
    apply w.trans
    change _ ≤ measure D (D.inputs x) J (D.noise x)
    rw [measure,if_pos y,expense,if_pos e,premium]
    apply Nat.mul_le_mul_left
    apply prod_le_prod'
    intro j _
    unfold restrict
    split
    · rename_i a
      rw [g j a,normalTest,if_pos (digits_on_line D p h l j)]
    exact le_rfl
  exact Nat.zero_le _

end
end Heal.Split.Ex

/-! ## MarksSum -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma low_sum :
    r^2 * (r^2 * ∑ x, lowRank D x) ≤ rankFactor r * 8554^2 * D.size := by
  have g : (∑ x, totalMarks D (D.inputs x) (D.noise x)) =
      ∑ a : Row ↥D.S, ∑ b : Row ↥D.S, ∑ w, totalMarks D (labels a b) w := by
    rw [← Equiv.sum_comp (DivMean.perm D).symm,Fintype.sum_prod_type,Fintype.sum_prod_type]
    rfl
  have e := sum_le_sum (s:=univ) (fun x _ => low_mark D x)
  rw [g] at e
  have t : r^2 * ∑ x, lowRank D x ≤ rankFactor r * DivMean.unitSum D := by
    apply (Nat.mul_le_mul_left _ e).trans
    rw [DivMean.unitSum,mul_sum,mul_sum]
    apply sum_le_sum
    intro a _
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun b _ => over_noise D (labels a b)
  apply (Nat.mul_le_mul_left _ t).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left (rankFactor r) (DivMean.units D)).trans_eq (by ring)

end
end Heal.Split.Ex

/-! ## ExGrowth -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


lemma log_pow {x : ℝ} (a : 1≤x) {k : ℕ} (t : 0<k) : Real.log x ^ k ≤ (k:ℝ)^k * x := by
  let y := x ^ ((k:ℝ)⁻¹)
  have p : 0<x := lt_of_lt_of_le zero_lt_one a
  have b : 0<y := by unfold y;positivity
  have e : y ^ k = x := by
    simpa [y] using Real.rpow_inv_natCast_pow p.le t.ne'
  have v : Real.log x ≤ k * y := by
    have h := congrArg Real.log e.symm
    rw [Real.log_pow] at h
    rw [h]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos b).trans
      (sub_le_self _ zero_le_one)) (by positivity)
  exact (pow_le_pow_left₀ (Real.log_nonneg a) v k).trans_eq (by rw [mul_pow,e])

def growth (u : ℝ) := 4*u^2*212^4

set_option maxRecDepth 6500 in
set_option maxHeartbeats 850000 in
lemma absorb {m w r x : ℝ} (v : 1 ≤ r) (_t : 0≤x)
    (a : m^17 ≤ 2^17*(r^16*Real.log r)) (e : 0≤m)
    (b : w^136 ≤ x^136*r^4) :
    m^2*w^2*Real.log r ^3 ≤ growth x * r^2 := by
  have y := Real.log_nonneg v
  have p : 0 < r := lt_of_lt_of_le zero_lt_one v
  have j := log_pow v (by decide : 0<212)
  have u := pow_le_pow_left₀ (by positivity) a 8
  have c : (212:ℝ)^212 ≤ (212:ℝ)^272 := pow_le_pow_right₀ (by norm_num) (by decide)
  have d : r^133 ≤ r^136 := pow_le_pow_right₀ v (by decide)
  apply le_of_pow_le_pow_left₀ (by decide : (68:ℕ)≠0) (by unfold growth;positivity)
  calc
    _ = ((m^17)^8*w^136)*(Real.log r)^204 := by ring
    _ ≤ ((2^17*(r^16*Real.log r))^8*(x^136*r^4))*(Real.log r)^204 :=
      mul_le_mul_of_nonneg_right (mul_le_mul u b (by positivity) (by positivity)) (by positivity)
    _ = 2^136*x^136*r^132*(Real.log r)^212 := by ring
    _ ≤ 2^136*x^136*r^132*(212^212*r) := mul_le_mul_of_nonneg_left j (by positivity)
    _ = 2^136*x^136*(212^212*r^133) := by ring
    _ ≤ 2^136*x^136*(212^272*r^136) :=
      mul_le_mul_of_nonneg_left (mul_le_mul c d (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold growth;ring

end
end Heal.Split.Ex

/-! ## ExFinish -/

namespace Heal.Split.Ex
open Finset Action Count Sample Large
open scoped Classical
noncomputable section


def sourceConst : ℝ :=
  growth (↑(6*DivMean.multiplier 136:ℕ)) * 2^7 * 23041^7 * 8554^2 * (cut:ℝ)^2 * 800

lemma sourceConst_nn : 0 ≤ sourceConst := by
  unfold sourceConst growth
  positivity

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

set_option maxRecDepth 5500 in
include D in
theorem absorption :
    (rankFactor r:ℝ)*8554^2 * gain r^2 * Real.log r * colors (width r) ≤ sourceConst * r^2 := by
  have a : (1:ℝ) ≤ r := by exact_mod_cast hr.out.pos
  have y : (priceFactor r:ℝ)^136 ≤ ((↑(6*DivMean.multiplier 136:ℕ)):ℝ)^136 * (r:ℝ)^4 :=
    by exact_mod_cast price_limit (by decide) hr.out.pos
  have z := absorb a (Nat.cast_nonneg (6*DivMean.multiplier 136))
    (width_bounds D.s.large).2.2.2 (Nat.cast_nonneg _) y
  have e : (rankFactor r:ℝ) = 2^7*(priceFactor r:ℝ)^2*23041^7 := by unfold rankFactor;push_cast;ring
  have f : (colors (width r):ℝ) = 800*(width r:ℝ)^2 := by unfold colors;push_cast;rfl
  rw [e,f]
  unfold sourceConst gain
  apply le_trans _ (le_of_eq (show
    (growth (↑(6*DivMean.multiplier 136:ℕ)) * (r:ℝ)^2) *
      (2^7 * 23041^7 * 8554^2 * (cut:ℝ)^2 * 800) = _ by ring))
  have h : (0:ℝ) ≤ 2^7 * 23041^7 * 8554^2 * (cut:ℝ)^2 * 800 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right z h)
  exact le_of_eq (by ring)

theorem rank_bound : (r:ℝ)^2 * ∑ x, weightedRank D x ≤ sourceConst * D.size := by
  have p : 0 < (r:ℝ) := by exact_mod_cast hr.out.pos
  have t : 0 ≤ Real.log r := zero_le_one.trans (log_pos D)
  have y : (r:ℝ)^2*((r:ℝ)^2 * ∑ x, (lowRank D x:ℝ)) ≤ (rankFactor r:ℝ)*8554^2*D.size := by
    exact_mod_cast low_sum D
  unfold weightedRank
  rw [← sum_mul,← sum_mul,← sum_mul]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(r:ℝ)^2 by positivity)
  calc
    _ = ((r:ℝ)^2*((r:ℝ)^2 * ∑ x, (lowRank D x:ℝ))) *
      (gain r^2*Real.log r*colors (width r)) := by ring
    _ ≤ ((rankFactor r:ℝ)*8554^2*D.size) * (gain r^2*Real.log r*colors (width r)) :=
      mul_le_mul_of_nonneg_right y (by positivity)
    _ = ((rankFactor r:ℝ)*8554^2 * gain r^2 * Real.log r * colors (width r)) * D.size := by ring
    _ ≤ (sourceConst * (r:ℝ)^2) * D.size :=
      mul_le_mul_of_nonneg_right (absorption D) (by positivity)
    _ = _ := by ring

def exConstant := 3*constant * (DivMean.rankConstant+sourceConst)
lemma ex_pos : 0 < exConstant := by
  have b := sourceConst_nn
  unfold exConstant constant DivMean.rankConstant
  positivity

theorem exceptional_bound : (r:ℝ)^2 * exPart D ≤ exConstant * D.size :=
  reduce_ex D (rank_bound D)

def ShortSupply := ∃ A : ℝ, 0<A ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ h : Fact r.Prime, r%3=1 →
    ∃ D : @Scheme r h, (r:ℝ)^2 * shortPart D ≤ A * D.size

theorem from_short (v : ShortSupply) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Select.Config n (K * Select.target n) := by
  obtain ⟨A,u,r₀,t⟩ := v
  apply from_normals
  refine ⟨A+exConstant,add_pos u ex_pos,r₀,?_⟩
  intro r g h j
  obtain ⟨D,b⟩ := t r g h j
  refine ⟨D,?_⟩
  rw [NormalCost,incidence_eq,mul_add,add_mul]
  exact add_le_add b (exceptional_bound D)

end
end Heal.Split.Ex

/-! ## Hot -/

namespace Heal.Split.Act
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


section
variable {K : Type} [Field K] {X : Frame K} {x y z : Col K}

def totalCoef (v : Col K) := v.a+v.u+v.v

def hot (X : Frame K) := ∃ v, mult X v = ⟨0,0,0⟩ ∧ totalCoef v ≠ 0

lemma no_hot (q : Col K) (e : ∀ i, dot q (X i)=1) : ¬ hot X := by
  rintro ⟨v,t,u⟩
  have b := rel t q
  rw [e,e,e,one_mul,one_mul,one_mul] at b
  exact u b

lemma cold_constant (u : X 0 ≠ ⟨0,0,0⟩) (e : Equal3 X) : ¬ hot X := by
  obtain ⟨y,v⟩ := first_pair u
  obtain ⟨z,g⟩ := finish_pair v
  obtain ⟨q,p,_⟩ := interpolate (by rw [g];exact one_ne_zero : det ![X 0,y,z] ≠ 0) 1 0 0
  apply no_hot q
  intro i
  rcases cases3 i with rfl|rfl|rfl
  · exact p
  · rwa [← e.1]
  rwa [← e.2]

lemma two_values {q : Col K} (u : dot q (X 0) = 1) (e : dot q (X 1) = 1)
    (t : mult X x = ⟨0,0,0⟩) :
    totalCoef x = (1-dot q (X 2)) * x.v := by
  have l := rel t q
  rw [u,e] at l
  unfold totalCoef
  linear_combination l

lemma hot_inj (h : hot X) (b : ¬parallel (X 0) (X 1))
    (t : mult X x = ⟨0,0,0⟩) (v : mult X y = ⟨0,0,0⟩)
    (e : totalCoef x = totalCoef y) : x=y := by
  obtain ⟨z,l⟩ := finish_pair b
  obtain ⟨q,d,g,_⟩ := interpolate (by rw [l];exact one_ne_zero : det ![X 0,X 1,z] ≠ 0) 1 1 0
  have a : 1-dot q (X 2) ≠ 0 := by
    intro p
    apply no_hot q _ h
    intro j
    rcases cases3 j with rfl|rfl|rfl
    · exact d
    · exact g
    exact (sub_eq_zero.mp p).symm
  rw [two_values d g t,two_values d g v] at e
  have c := mul_left_cancel₀ a e
  have r := two_coord b (fun p => rel t p) (fun p => by rw [c];exact rel v p)
  exact col_ext r.1 r.2 c

def flipX (X : Frame K) : Frame K := ![X 0,X 2,X 1]
def flipV (v : Col K) : Col K := ⟨v.a,v.v,v.u⟩

lemma flip_rel (t : mult X x = ⟨0,0,0⟩) : mult (flipX X) (flipV x) = ⟨0,0,0⟩ := by
  have e : mult (flipX X) (flipV x) = mult X x := by
    apply col_ext <;> simp [mult,flipX,flipV,add_right_comm]
  exact e.trans t

lemma flip_sum (v : Col K) : totalCoef (flipV v) = totalCoef v :=
  add_right_comm _ _ _

lemma active_class (h : hot X) (b : ¬(parallel (X 0) (X 1) ∧ parallel (X 0) (X 2)))
    (t : mult X x = ⟨0,0,0⟩) (v : mult X y = ⟨0,0,0⟩)
    (e : totalCoef x = totalCoef y) : x=y := by
  by_cases l : parallel (X 0) (X 1)
  · obtain ⟨w,m,u⟩ := h
    have f : hot (flipX X) := ⟨flipV w,flip_rel m,by rwa [flip_sum]⟩
    have r := hot_inj f (fun j => b ⟨l,j⟩) (flip_rel t) (flip_rel v)
      (by rw [flip_sum,flip_sum,e])
    exact congrArg flipV r
  exact hot_inj h l t v e

end

end
end Heal.Split.Act

/-! ## ProductsA -/

namespace Heal.Split.Act
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r) (x : D.Sources)

def frame (l : Place) := modFrame (place D.s l) (D.source x)
def active (l : Place) := hot (frame D x l)

lemma same_column (v : D.filtered x) (l : Place) (i j : Fin 3)
    (a : parallel (frame D x l i) (frame D x l j)) : frame D x l i = frame D x l j := by
  let p := D.inputs x
  let w := D.noise x
  have g := D.s.realizes D.t p w
  have c : D.s.admitted D.t p w := v.1
  cases l with
  | none =>
    change parallel (cast r (D.s.matrix D.t p w i)) (cast r (D.s.matrix D.t p w j)) at a
    rw [(g i).1,(g j).1] at a
    have y := special_parallel D.s.thirty D.a (grids D x i).1 (grids D x j).1 a
    change cast r (D.s.matrix D.t p w i) = cast r (D.s.matrix D.t p w j)
    rw [(g i).1,(g j).1]
    exact congrArg special y
  | some j' =>
    have h (o : Fin 3) : frame D x (some j') o =
        D.s.ordinary D.t j' (coord j' (p o)) (w j' o) := (g o).2 j'
    rw [h,h] at a ⊢
    obtain ⟨e,f⟩ := (Params.admissible_pair D.a ((grids D x i).atSite j')
      ((grids D x j).atSite j') (c i j') (c j j')).mp a
    change w j' i=w j' j at f
    rw [show coord j' (p i)=coord j' (p j) from e,f]

lemma full_rank (v : D.filtered x) {l : Place} (g : active D x l) :
    ¬ OneRank (frame D x l) := by
  intro a
  exact cold_constant (X:=frame D x l) (every_column D x 0 l)
    ⟨same_column D x v l _ _ a.1,same_column D x v l _ _ a.2⟩ g

def A := mask D.s fun l => ¬active D x l
def B := mask D.s (active D x)
def first (l : Place) := active D x l ∨ forced (frame D x l) 0 1 2
def second (l : Place) := active D x l ∨ ¬parallel (frame D x l 0) (frame D x l 1)
def M := mask D.s (first D x)
def L := mask D.s (second D x)
abbrev rank := D.s.D₂ (D.source x)

lemma AB : A D x * B D x = D.s.h := by
  rw [A,B,mask,mask,← prod_mul_distrib,← place_prod]
  apply prod_congr rfl
  intro l _
  by_cases t : active D x l <;> simp [t]

lemma MLR (v : D.filtered x) :
    M D x * L D x * rank D x = D.s.h * B D x := by
  rw [M,L,rank,B,mask,mask,mask,D₂_prod,← place_prod,
    ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  let p := place D.s l
  change (if first D x l then p else 1) * (if second D x l then p else 1) *
    (if OneRank (frame D x l) then p else 1) = p * (if active D x l then p else 1)
  by_cases t : active D x l
  · simp [first,second,t,full_rank D x v t]
  by_cases y : parallel (frame D x l 0) (frame D x l 1)
  · by_cases z : parallel (frame D x l 0) (frame D x l 2) <;>
      simp [first,second,forced,OneRank,t,y,z]
  simp [first,second,forced,OneRank,t,y]

lemma mask_mono {P Q : Place → Prop} (h : ∀ l, P l → Q l) : mask D.s P ≤ mask D.s Q := by
  apply prod_le_prod'
  intro l _
  by_cases t : P l
  · simp [t,h l t]
  have v := (primePlace D.s l).out.pos
  split_ifs <;> omega

lemma BM : B D x ≤ M D x := mask_mono D fun _ h => Or.inl h
lemma BL : B D x ≤ L D x := mask_mono D fun _ h => Or.inl h

end
end Heal.Split.Act

/-! ## ResidueA -/

namespace Heal.Split.Act
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r) (x : D.Sources)
    {n m : V}

lemma sigma_cast (l : Place) (n : V) :
    (Large.sigma n : ZMod (place D.s l)) = totalCoef (cast (place D.s l) n) := by
  simp [Large.sigma,totalCoef,cast]

lemma cold_sum (g : fits D.s (D.source x) n) : (A D x:ℤ) ∣ Large.sigma n := by
  apply mask_divides D.s
  intro l h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,sigma_cast]
  exact Classical.byContradiction fun e => h ⟨_,(mem_filter.mp (local_mem D.s g l)).2,e⟩

lemma two_classes (v : D.filtered x) (g : fits D.s (D.source x) n)
    (t : fits D.s (D.source x) m) (u : Large.sigma n = Large.sigma m)
    (l : Place) (h : active D x l) : cast (place D.s l) n = cast (place D.s l) m :=
  active_class h (full_rank D x v h)
    (mem_filter.mp (local_mem D.s g l)).2 (mem_filter.mp (local_mem D.s t l)).2
    (by rw [← sigma_cast,← sigma_cast,u])

lemma first_class (v : D.filtered x) (g : fits D.s (D.source x) n)
    (t : fits D.s (D.source x) m) (u : Large.sigma n = Large.sigma m) :
    (n.v:ZMod (M D x))=m.v := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  apply mask_divides D.s
  intro l h
  rcases h with a|a
  · exact (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (congrArg Col.v (two_classes D x v g t u l a))
  have p {w : V} (e : fits D.s (D.source x) w) : (place D.s l:ℤ) ∣ w.v :=
    forced_zero (by decide : (0:Fin 3)≠1) (by decide : (0:Fin 3)≠2) (by decide)
      (every_column D x 0 l) (mem_filter.mp (local_mem D.s e l)).2 a
  exact dvd_sub (p t) (p g)

lemma next_class (v : D.filtered x) (g : fits D.s (D.source x) n)
    (t : fits D.s (D.source x) m) (u : Large.sigma n = Large.sigma m) (a : n.v=m.v) :
    (n.u:ZMod (L D x))=m.u := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  apply mask_divides D.s
  intro l h
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  rcases h with b|b
  · exact congrArg Col.u (two_classes D x v g t u l b)
  have y : mult (frame D x l) (cast (place D.s l) n) = ⟨0,0,0⟩ :=
    (mem_filter.mp (local_mem D.s g l)).2
  have z : mult (frame D x l) (cast (place D.s l) m) = ⟨0,0,0⟩ :=
    (mem_filter.mp (local_mem D.s t l)).2
  have e : (cast (place D.s l) n).v=(cast (place D.s l) m).v :=
    congrArg (fun d : ℤ => (d:ZMod (place D.s l))) a
  exact (two_coord b (fun q => rel y q) (fun q => by rw [e];exact rel z q)).2

end
end Heal.Split.Act

/-! ## CountA -/

namespace Heal.Split.Act
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r) (x : D.Sources)

def tag (R : ℕ) (n : V) :=
  (indexS (A D x) (Large.sigma n),slice R (M D x) n.v,slice R (L D x) n.u)

def choices (R : ℕ) := (range (3*R/A D x) ×ˢ (univ : Finset Bool)) ×ˢ
  range (2*R/M D x+1) ×ˢ range (2*R/L D x+1)

theorem count_choices (y : D.filtered x) {T : Finset V} {R : ℕ} (b : ∀ n ∈ T, ht n ≤ R)
    (g : ∀ n ∈ T, fits D.s (D.source x) n) (z : ∀ n ∈ T, Large.sigma n ≠ 0) :
    T.card ≤ 3*R/A D x*2*((2*R/M D x+1)*(2*R/L D x+1)) := by
  have v : T.card ≤ (choices D x R).card := by
    apply card_le_card_of_injOn (tag D x R)
    · intro n e
      have s := ht_le.mp (b n e)
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr
        (index_lt (Int.natAbs_pos.mpr (z n e)) (sum_size (b n e)) (cold_sum D x (g n e))),
        mem_univ _⟩,mem_product.mpr ⟨mem_range.mpr (encode_slice s.2.2),
          mem_range.mpr (encode_slice s.2.1)⟩⟩
    intro n e m f d
    have a := index_inj (Int.natAbs_pos.mpr (z n e)) (Int.natAbs_pos.mpr (z m f))
      (cold_sum D x (g n e)) (cold_sum D x (g m f)) (congrArg Prod.fst d)
    have u := ht_le.mp (b n e)
    have w := ht_le.mp (b m f)
    have t := slice_inj (mask_pos D.s _) u.2.2 w.2.2 (congrArg (fun c => c.2.1) d)
      (first_class D x y (g n e) (g m f) a)
    have l := slice_inj (mask_pos D.s _) u.2.1 w.2.1 (congrArg (fun c => c.2.2) d)
      (next_class D x y (g n e) (g m f) a t)
    unfold Large.sigma at a
    exact col_ext (by omega) l t
  simpa only [choices,card_product,card_range,card_univ,Fintype.card_bool] using v

end
end Heal.Split.Act

/-! ## BoxesA -/

namespace Heal.Split.Act
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


lemma quotient_counts {T R A B M L D h : ℕ}
    (v : T ≤ 3*R/A*2*((2*R/M+1)*(2*R/L+1)))
    (_p : 0<A) (_q : 0<B) (u : B≤M) (t : B≤L)
    (e : A*B=h) (y : M*L*D=h*B) :
    T*h^2 ≤ 6*R*(4*R^2*D + 4*R*h + h*B) := by
  let a := 3*R/A
  let b := 2*R/M
  let c := 2*R/L
  have f : a*A ≤ 3*R := Nat.div_mul_le_self .. 
  have g : b*M ≤ 2*R := Nat.div_mul_le_self ..
  have k : c*L ≤ 2*R := Nat.div_mul_le_self ..
  have s : b*B ≤ 2*R := (Nat.mul_le_mul_left _ u).trans g
  have l : c*B ≤ 2*R := (Nat.mul_le_mul_left _ t).trans k
  have r : b*c*(h*B) ≤ 4*R^2*D := by
    rw [← y]
    exact (le_of_eq (by ring)).trans
      ((Nat.mul_le_mul_right D (Nat.mul_le_mul g k)).trans_eq (by ring))
  have w : (b+1)*(c+1)*(h*B) ≤ 4*R^2*D + 4*R*h + h*B := by
    calc
      _ = b*c*(h*B)+(b*B+c*B)*h+h*B := by ring
      _ ≤ 4*R^2*D+(2*R+2*R)*h+h*B := Nat.add_le_add_right (Nat.add_le_add r
        (Nat.mul_le_mul_right h (Nat.add_le_add s l))) _
      _ = _ := by ring
  apply (Nat.mul_le_mul_right _ v).trans
  calc
    _ = 2*(a*A)*((b+1)*(c+1)*(h*B)) := by rw [← e]; unfold a b c;ring
    _ ≤ 2*(3*R)*(4*R^2*D+4*R*h+h*B) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ f) w
    _ = _ := by ring

def scaleLoss : ℕ := 23040^6
def constantA : ℕ := 6*(16+9*scaleLoss)

lemma relative {T R A B D m h : ℕ} (v : T*h^2 ≤ 6*R*(4*R^2*D+4*R*h+h*B))
    (s : A ≤ 3*R) (w : 0<m) (b : B ≤ scaleLoss*m*A) (e : A*B=h) :
    T*h^2 ≤ constantA * R^3 * (D+m*B) := by
  have f : h ≤ 3*R*B := e.symm.le.trans (Nat.mul_le_mul_right B s)
  have g : h*B ≤ 9*scaleLoss*R^2*(m*B) := by
    exact (Nat.mul_le_mul f (b.trans (Nat.mul_le_mul_left _ s))).trans_eq (by ring)
  have t : 4*R*h ≤ 12*R^2*(m*B) := by
    apply (Nat.mul_le_mul_left _ f).trans
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left B w))
    exact le_of_eq (by ring)
  apply v.trans
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left t _) g)).trans
  unfold constantA
  apply le_trans _ (le_of_eq (show
    6*R*(4*R^2*D + 12*R^2*(m*B) + 9*scaleLoss*R^2*(m*B)) +
      6*R^3*((12+9*scaleLoss)*D+4*(m*B)) = _ by ring))
  exact Nat.le_add_right .. 

end
end Heal.Split.Act

/-! ## ColdA -/

namespace Heal.Split.Act
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r) (x : D.Sources)

lemma special_cold (v : D.filtered x) : ¬active D x none := by
  obtain ⟨i,j,a,e⟩ := (vand_zero _).mp v.2.1
  obtain ⟨k,b,c⟩ := remaining (i:=i) (j:=j)
  let X := frame D x none
  have h (o : Fin 3) : X o = special (xs (D.inputs x) o) :=
    (D.s.realizes D.t (D.inputs x) (D.noise x) o).1
  have l : X i = X j := by rw [h,h,e]
  have t : X i ≠ ⟨0,0,0⟩ := every_column D x i none
  have g : ∃ q, dot q (X i) = 1 ∧ dot q (X k)=1 := by
    by_cases u : parallel (X i) (X k)
    · have p : X i=X k := same_column D x v none i k u
      obtain ⟨y,r⟩ := first_pair t
      obtain ⟨z,j⟩ := finish_pair r
      obtain ⟨q,g,_⟩ := interpolate (by rw [j];exact one_ne_zero : det ![X i,y,z] ≠ 0) 1 0 0
      exact ⟨q,g,p ▸ g⟩
    obtain ⟨z,j⟩ := finish_pair u
    obtain ⟨q,g,f,_⟩ := interpolate (by rw [j];exact one_ne_zero : det ![X i,X k,z] ≠ 0) 1 1 0
    exact ⟨q,g,f⟩
  obtain ⟨q,m,n⟩ := g
  apply no_hot (X:=X) q
  intro o
  have j1 : o=i ∨ o=j ∨ o=k := by omega
  rcases j1 with rfl|rfl|rfl
  · exact m
  · rwa [← l]
  exact n

lemma flat_cold (j : Site) (d : flat j) : ¬active D x (some j) := by
  apply no_hot (X:=frame D x (some j)) ⟨1,0,0⟩
  intro i
  have e : frame D x (some j) i =
      D.s.ordinary D.t j (coord j (D.inputs x i)) (D.noise x j i) :=
    (D.s.realizes D.t (D.inputs x) (D.noise x) i).2 j
  rw [e]
  simp only [dot,Params.ordinary,stretch,cast,D.s.raw_fixed D.t j d,Int.cast_one,one_mul,
    zero_mul,add_zero]

def multiplier (j : Site) := if active D x (some j) then D.s.P j else 1

lemma ordinary_product (v : D.filtered x) : B D x = ∏ j, multiplier D x j := by
  rw [B,mask,Fintype.prod_option,if_neg (special_cold D x v),one_mul]
  rfl

lemma hot_limit (v : D.filtered x) :
    B D x ≤ 23040^3 * (r*width r)^9 := by
  have q (j : Site) : multiplier D x j ≤ if flat j then 1 else 23040*(r*width r)^3 := by
    by_cases u : flat j
    · simp [multiplier,flat_cold D x j u,u]
    rw [if_neg u,multiplier]
    have h := D.u.bounded j
    rw [(D.u.sizes _).2,dim,if_neg u] at h
    split
    · exact h
    exact (D.s.prime j).pos.trans_le h
  rw [ordinary_product D x v]
  apply (prod_le_prod' (s:=univ) (fun j _ => q j)).trans
  rw [prod_seven]
  change 1*(1*(23040*(r*width r)^3*(1*(1*(23040*(r*width r)^3*(23040*(r*width r)^3)))))) ≤ _
  exact le_of_eq (by ring)

end
end Heal.Split.Act

/-! ## PlaneA -/

namespace Heal.Split.Act
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r) (x : D.Sources)

lemma loss (v : D.filtered x) : B D x ≤ scaleLoss*width r*A D x := by
  have b : 0 < B D x := mask_pos D.s _
  apply le_of_mul_le_mul_right _ b
  rw [mul_assoc (scaleLoss*width r),AB]
  have l : r * (r*width r)^17 ≤ D.s.h :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<180^7))).trans D.u.modulus.1
  apply (Nat.mul_le_mul (hot_limit D x v) (hot_limit D x v)).trans
  apply le_trans _ (Nat.mul_le_mul_left _ l)
  exact le_of_eq (by unfold scaleLoss;ring)

theorem equation26 (y : D.filtered x) {T : Finset V} {R : ℕ} (b : ∀ n ∈ T, ht n ≤ R)
    (g : ∀ n ∈ T, fits D.s (D.source x) n) (z : ∀ n ∈ T, Large.sigma n ≠ 0) :
    T.card * D.s.h^2 ≤ 6*R*(4*R^2*rank D x + 4*R*D.s.h + D.s.h*B D x) :=
  quotient_counts (count_choices D x y b g z) (mask_pos D.s _) (mask_pos D.s _)
    (BM D x) (BL D x) (AB D x) (MLR D x y)

theorem short_count (y : D.filtered x) {T : Finset V} {R : ℕ} (b : ∀ n ∈ T, ht n ≤ R)
    (g : ∀ n ∈ T, fits D.s (D.source x) n) (z : ∀ n ∈ T, Large.sigma n ≠ 0) :
    T.card * D.s.h^2 ≤ constantA * R^3 * (rank D x + width r*B D x) := by
  rcases eq_empty_or_nonempty T with e|⟨n,h⟩
  · simp [e]
  have p := Nat.le_of_dvd (Int.natAbs_pos.mpr (z n h))
    (Int.natAbs_dvd_natAbs.mpr (cold_sum D x (g n h)))
  rw [Int.natAbs_natCast] at p
  exact relative (equation26 D x y b g z) (p.trans (sum_size (b n h))) D.u.pos
    (loss D x y) (AB D x)

end
end Heal.Split.Act

/-! ## AnnA -/

namespace Heal.Split.Act
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r) (x : D.Sources)

def allowed := D.filtered x ∧ D.chosenDet x = 0
def feeHot : ℝ := if allowed D x then B D x else 0
lemma feeHot_nn : 0 ≤ feeHot D x := by unfold feeHot;split <;> positivity

def notZero := (candidates D x).filter fun n => short D n ∧ Large.sigma n≠0
def payout := ∑ n ∈ notZero D x, factorH D.s n

def major := DivMean.rankCost D x + width r * feeHot D x
lemma major_nn : 0 ≤ major D x := by
  have u := feeHot_nn D x
  unfold major DivMean.rankCost
  split <;> positivity

lemma active_band {R : ℕ} {T : Finset V} (p : 0<R) (t : T ⊆ notZero D x)
    (a : ∀ n ∈ T, ht n ≤ R) (l : ∀ n ∈ T, R/2 < ht n) :
    ∑ n ∈ T, factorH D.s n ≤ 8*constantA*major D x := by
  have z := major_nn D x
  rcases eq_empty_or_nonempty T with e|⟨m,y⟩
  · rw [e,sum_empty];positivity
  have b (n) (h : n ∈ T) := mem_filter.mp (mem_filter.mp (t h)).1
  have v := (b m y).2.2.2.2
  have w := short_count D x v.1 a (fun n h => (b n h).2.2.2.1)
    (fun _ h => (mem_filter.mp (t h)).2.2)
  have q : (T.card:ℝ)*D.s.h^2 ≤ constantA*(R:ℝ)^3 * major D x := by
    rw [major,DivMean.rankCost,if_pos v,feeHot,if_pos (show allowed D x from v)]
    exact_mod_cast w
  have h (n : V) (w : n ∈ T) : factorH D.s n ≤ (D.s.h:ℝ)^2 / ((R:ℝ)/2)^3 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    have y := l n w
    exact_mod_cast (show R ≤ ht n*2 by omega)
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact q.trans_eq (by ring)

def lump : ℝ := 2*(8*constantA)*144

theorem nonzero_price :
    payout D x ≤ lump * (major D x * Real.log r) := by
  have e := major_nn D x
  have c : (0:ℝ) ≤ 8*constantA*major D x := by positivity
  apply (dyadic (T:=notZero D x) c (fun n h =>
    ht_pos.mpr (Count.nonzero (mem_filter.mp (mem_filter.mp h).1).2.1))
    (fun _ p _ => active_band D x p) (8*D.N^2)
    (fun _ h => mem_box.mp (mem_filter.mp (mem_filter.mp h).1).1)).trans
  exact (mul_le_mul_of_nonneg_left (log_radius D) (mul_nonneg (by norm_num) c)).trans_eq
    (by unfold lump;ring)

end
end Heal.Split.Act

/-! ## ActInput -/

namespace Heal.Split.Act
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def zeroSlice (x : D.Sources) (n : V) : ℝ :=
  if short D n ∧ Large.sigma n=0 then factorH D.s n * (ticket D x n / D.q) else 0
def zeroPart := ∑ x, ∑ n ∈ candidates D x, zeroSlice D x n
def nonzeroPart := ∑ x, payout D x
def activePart := (width r:ℝ)*(∑ x, feeHot D x)*Real.log r

lemma short_eq : shortPart D = 10*(zeroPart D + nonzeroPart D) := by
  rw [shortPart,zeroPart,nonzeroPart,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [payout,notZero,sum_filter,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro n _
  unfold feeA zeroSlice
  by_cases a : short D n <;> by_cases b : Large.sigma n = 0 <;> simp [a,b] <;> ring

lemma lump_pos : 0<lump := by unfold lump constantA;positivity

theorem nonzero_mean {A : ℝ} (v : (r:ℝ)^2 * activePart D ≤ A * D.size) :
    (r:ℝ)^2 * nonzeroPart D ≤ lump * (DivMean.rankConstant + A)*D.size := by
  have t := sum_le_sum (s:=univ) (fun x _ => nonzero_price D x)
  rw [← mul_sum,← sum_mul] at t
  unfold major at t
  rw [sum_add_distrib,← mul_sum,add_mul] at t
  apply (mul_le_mul_of_nonneg_left t (sq_nonneg (r:ℝ))).trans
  rw [mul_left_comm,mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add (DivMean.singular_rank D) v) lump_pos.le).trans_eq
    (by ring)

def Remaining := ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ h : Fact r.Prime, r%3=1 → ∃ D : @Scheme r h,
      (r:ℝ)^2 * activePart D ≤ A*D.size ∧ (r:ℝ)^2 * zeroPart D ≤ B*D.size

theorem from_two (a : Remaining) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Select.Config n (K * Select.target n) := by
  obtain ⟨A,B,v,w,r₀,u⟩ := a
  have c := lump_pos
  have b : 0 < DivMean.rankConstant := by unfold DivMean.rankConstant;positivity
  apply from_short
  refine ⟨10*(B+lump*(DivMean.rankConstant+A)),by positivity,r₀,?_⟩
  intro r f h g
  obtain ⟨D,y,z⟩ := u r f h g
  refine ⟨D,?_⟩
  rw [short_eq,mul_left_comm,mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add z (nonzero_mean D y)) (by norm_num :
    (0:ℝ)≤10)).trans_eq (by ring)

end
end Heal.Split.Act

/-! ## Mix -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


abbrev Knob (K : Type) [Field K] := Kˣ × K
abbrev Block (K : Type) [Field K] := Knob K × Knob K × K × K

section
variable {K : Type} [Field K]

def firstRow (j : Site) (w : Block K) : Knob K :=
  if flat j then (1,0) else w.1

def transformMat (j : Site) (w : Block K) : Frame K :=
  let u := firstRow j w
  let v := w.2.1
  ![⟨u.1,v.2*u.1,w.2.2.1⟩,
    ⟨u.2,v.2*u.2+v.1,w.2.2.2⟩,
    ⟨0,0,((u.1:K)*v.1)⁻¹⟩]

lemma unit_det (j : Site) (w : Block K) : det (transformMat j w) = 1 := by
  let u := firstRow j w
  let v := w.2.1
  have h : (u.1:K)*v.1 ≠ 0 := mul_ne_zero u.1.ne_zero v.1.ne_zero
  rw [transformMat,Heal.Split.cross]
  change 0*_ - 0*_ + ((u.1:K)*v.1)⁻¹*(u.1*(v.2*u.2+v.1)-u.2*(v.2*u.1)) = 1
  rw [show (u.1:K)*(v.2*u.2+v.1)-u.2*(v.2*u.1) = (u.1:K)*v.1 by ring]
  simpa using inv_mul_cancel₀ h

def mix (j : Site) (w : Block K) := sl3 (transformMat j w) (unit_det j w)

lemma flat_first {j : Site} (w : Block K) (a : flat j) (x : Col K) :
    ((mix j w).act x).a = x.a := by
  simp [mix,sl3,transformMat,firstRow,a,apply3]

lemma expr (j : Site) (w : Block K) (x : Col K) :
    (mix j w).act x =
      let u := firstRow j w
      let v := w.2.1
      (⟨u.1*x.a + u.2*x.u, (v.2*u.1)*x.a+(v.2*u.2+v.1)*x.u,
        w.2.2.1*x.a+w.2.2.2*x.u+((u.1:K)*v.1)⁻¹*x.v⟩ : Col K) := by
  simp [mix,sl3,transformMat,apply3]

lemma lin2 {x y : Col K} (u : x.a*y.u-y.a*x.u ≠ 0) {a b c d : K}
    (l : a*x.a+b*x.u=c*x.a+d*x.u) (r : a*y.a+b*y.u=c*y.a+d*y.u) : a=c ∧ b=d := by
  constructor <;> apply mul_right_cancel₀ u
  · linear_combination y.u*l-x.u*r
  linear_combination x.a*r-y.a*l

lemma recover {j : Site} {w z : Block K} {x y : Col K}
    (u : x.a*y.u-y.a*x.u ≠ 0)
    (h : (mix j w).act x=(mix j z).act x)
    (g : (mix j w).act y=(mix j z).act y)
    (f : flat j → w.1=z.1) : w=z := by
  simp only [expr,Col.mk.injEq] at h g
  have a := lin2 u h.1 g.1
  have r : firstRow j w = firstRow j z := Prod.ext (Units.ext a.1) a.2
  have e : w.1 = z.1 := by
    by_cases b : flat j
    · exact f b
    simpa only [firstRow,if_neg b] using r
  rw [r] at h g
  have d := lin2 u h.2.1 g.2.1
  have s : w.2.1.2 = z.2.1.2 := mul_right_cancel₀ (firstRow j z).1.ne_zero d.1
  have t : w.2.1.1 = z.2.1.1 := Units.ext (add_left_cancel (s ▸ d.2))
  rw [t] at h g
  have p := lin2 u (add_right_cancel h.2.2) (add_right_cancel g.2.2)
  exact Prod.ext e (Prod.ext (Prod.ext t s) (Prod.ext p.1 p.2))

end

end
end Heal.Split.Random

/-! ## LocalR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime]
abbrev Blocks (r : ℕ) [Fact r.Prime] := Site → Block (ZMod r)

def vary (t : Code r) (f : Blocks r) : Code r where
  μ := t.μ
  noncube := t.noncube
  T := fun j => mix j (f j)
  fixed := fun _ e => flat_first _ e

def node (s : Params r) (t : Code r) (j : Site) (a : ZMod r) :=
  Heal.Split.triple (idx j) a (Heal.Split.coeff t.μ j / (s.co j:ZMod r))

abbrev Seed (s : Params r) (j : Site) := Block (ZMod r) × Row (s.Digit j)

variable (s : Params r) (t : Code r) (j : Site) (p : Row (Point (ZMod r)))

def draw (v : Seed s j) : Mat :=
  fun i => s.raw (vary t (fun _ => v.1)) j (coord j (p i)) (v.2 i)

lemma val_eq (v : Seed s j) (i : Fin 3) :
    cast r (draw s t j p v i) = (mix j v.1).act (node s t j (coord j (p i))) :=
  s.raw_cast _ _ _ _

lemma seed_eq {v w : Seed s j} (a : v.1=w.1) (h : draw s t j p v=draw s t j p w) : v=w := by
  refine Prod.ext a ?_
  funext i
  have y := congrFun h i
  unfold draw at y
  rw [a] at y
  exact Params.recover_digits y

def dummy (v : Seed s j) : Knob (ZMod r) := if flat j then v.1.1 else (1,0)

lemma different_seed {S : Finset (ZMod r)} (a : Alphabet S) (b : ∀ i, Grid S (p i))
    {i k : Fin 3} (c : coord j (p i) ≠ coord j (p k)) {v w : Seed s j}
    (d : draw s t j p v=draw s t j p w) (e : dummy s j v=dummy s j w) : v=w := by
  have g : (node s t j (coord j (p i))).a * (node s t j (coord j (p k))).u -
      (node s t j (coord j (p k))).a * (node s t j (coord j (p i))).u ≠ 0 :=
    fun y => c (ratio_sep a s.thirty _ ((b i).atSite j) ((b k).atSite j) y)
  apply seed_eq s t j p _ d
  apply recover (j:=j) g
  · rw [← val_eq s t j p v i,← val_eq s t j p w i,d]
  · rw [← val_eq s t j p v k,← val_eq s t j p w k,d]
  intro y
  simpa [dummy,y] using e

def extra (v : Seed s j) := (mix j v.1).act ⟨0,1,0⟩

lemma same_seed {S : Finset (ZMod r)} (a : Alphabet S) (b : ∀ i, Grid S (p i))
    {v w : Seed s j} (d : draw s t j p v=draw s t j p w) (e : extra s j v=extra s j w)
    (l : ¬ flat j) : v=w := by
  have g : (node s t j (coord j (p 0))).a * 1 - 0 * (node s t j (coord j (p 0))).u ≠ 0 := by
    rw [zero_mul,sub_zero,mul_one]
    exact A_ne _ (a.nz ((b 0).atSite j))
  apply seed_eq s t j p _ d
  apply recover (j:=j) (x:=node s t j (coord j (p 0))) (y:=⟨0,1,0⟩) g _ e (fun y => (l y).elim)
  rw [← val_eq s t j p v 0,← val_eq s t j p w 0,d]

lemma block_size (r : ℕ) [h : Fact r.Prime] :
    r^6 ≤ 4*Fintype.card (Block (ZMod r)) := by
  simp only [Block,Knob,Fintype.card_prod,Fintype.card_units,ZMod.card]
  have a : r ≤ 2*(r-1) := by have := h.out.two_le;omega
  exact (le_of_eq (by ring : r^6=r^2*r^4)).trans
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a 2)).trans_eq (by ring))

lemma seed_size : r^6*s.size j^3 ≤ 4*Fintype.card (Seed s j) := by
  rw [Fintype.card_prod,row_card,s.card_digit,← mul_assoc]
  exact Nat.mul_le_mul_right _ (block_size r)

end
end Heal.Split.Random

/-! ## SlicesR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


def crossSection (R : ℕ) (w : V) := (box R).filter fun z => dot w z=0

lemma mem_crossSection {R : ℕ} {w z : V} :
    z ∈ crossSection R w ↔ ht z ≤ R ∧ dot w z=0 := by
  rw [crossSection,mem_filter,mem_box]

def viable (R : ℕ) :=
  (box (2*R^2)).filter fun w => Prim w ∧ ∃ x ∈ crossSection R w,
    ∃ y ∈ crossSection R w, ¬ parallel x y

lemma good_plane {w : V} {R : ℕ} (e : w ∈ viable R) : Prim w := (mem_filter.mp e).2.1
lemma viable_ht {w : V} {R : ℕ} (e : w ∈ viable R) : ht w ≤ 2*R^2 := mem_box.mp (mem_filter.mp e).1

lemma plane_size {R N : ℕ} (v : R ≤ N) {w : V} (e : w ∈ viable R) :
    (crossSection N w).card * ht w ≤ 18*N^2 := by
  obtain ⟨_,p,x,a,y,b,d⟩ := mem_filter.mp e
  have h := mem_crossSection.mp a
  have l := mem_crossSection.mp b
  apply plane (Count.nonzero p) (fun z t => (mem_crossSection.mp t).1)
    (fun z => dot w z=0) _ (fun _ u => u) _ h.2 l.2 (h.1.trans v) (l.1.trans v) d
  · intro x t y u
    rw [dot_sub,(mem_crossSection.mp t).2,(mem_crossSection.mp u).2,sub_self]
  intro x t y u k
  exact below p (normal t u) (mt zero_cross.mp k)

lemma make_plane {R : ℕ} {x y z : V} (a : ht x ≤ R) (b : ht y ≤ R)
    (e : ¬ parallel x y) (u : dot (cross3 x y) z = 0) :
    ∃ w ∈ viable R, dot w x=0 ∧ dot w y=0 ∧ dot w z=0 := by
  have t := mt zero_cross.mp e
  obtain ⟨w,g,h,l⟩ := Count.decompose t
  have v (c : V) (p : dot (cross3 x y) c=0) : dot w c=0 := by
    apply mul_left_cancel₀ (by exact_mod_cast h.ne' : (content (cross3 x y):ℤ)≠0)
    rw [mul_zero]
    rw [l] at p
    simp only [dot,scaleCol] at p ⊢
    linear_combination p
  have d : dot w x = 0 := v x (by unfold dot cross3;ring)
  have k : dot w y = 0 := v y (by unfold dot cross3;ring)
  have m : ht w ≤ 2*R^2 := by
    have j := ht_cross x y
    rw [l,ht_scale,Int.natAbs_natCast] at j
    exact (Nat.le_mul_of_pos_left _ h).trans (j.trans ((Nat.mul_le_mul
      (Nat.mul_le_mul_left _ a) b).trans_eq (by ring)))
  exact ⟨w,mem_filter.mpr ⟨mem_box.mpr m,g,x,mem_crossSection.mpr ⟨a,d⟩,
    y,mem_crossSection.mpr ⟨b,k⟩,e⟩,d,k,v z u⟩

end
end Heal.Split.Random

/-! ## SectionsR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


def projectTwo (D w : V) :=
  if D.a ≠ 0 then (w.u,w.v) else if D.u ≠ 0 then (w.a,w.v) else (w.a,w.u)

lemma section_crude {D : V} (h : D ≠ Count.zero) {R : ℕ} (v : 0<R)
    {T : Finset V} (b : ∀ w ∈ T, ht w ≤ R) (z : ∀ w ∈ T, dot w D=0) :
    T.card ≤ 9*R^2 := by
  let I := Icc (-(R:ℤ)) (R:ℤ)
  have d : T.card ≤ (I ×ˢ I).card := by
    apply card_le_card_of_injOn (projectTwo D)
    · intro w e
      have a := ht_le.mp (b w e)
      simp only [projectTwo,mem_product,I,mem_Icc]
      split
      · simp only;omega
      split <;> simp only <;> omega
    intro x a y t e
    have u := z x a
    have l := z y t
    unfold dot at u l
    by_cases f : D.a ≠ 0
    · simp only [projectTwo,if_pos f,Prod.mk.injEq] at e
      refine col_ext (mul_right_cancel₀ f ?_) e.1 e.2
      rw [e.1,e.2] at u
      linear_combination u-l
    by_cases g : D.u ≠ 0
    · simp only [projectTwo,if_neg f,if_pos g,Prod.mk.injEq] at e
      refine col_ext e.1 (mul_right_cancel₀ g ?_) e.2
      rw [e.1,e.2] at u
      linear_combination u-l
    have j : D.v ≠ 0 := fun k => h (col_ext (not_ne_iff.mp f) (not_ne_iff.mp g) k)
    simp only [projectTwo,if_neg f,if_neg g,Prod.mk.injEq] at e
    refine col_ext e.1 e.2 (mul_right_cancel₀ j ?_)
    rw [e.1,e.2] at u
    linear_combination u-l
  have t : I.card ≤ 3*R := by rw [show I = Icc (-(R:ℤ)) (R:ℤ) from rfl,Int.card_Icc];omega
  rw [card_product] at d
  exact d.trans ((Nat.mul_le_mul t t).trans_eq (by ring))

theorem plane_sum {T : Finset V} {R d B : ℕ} (c : T ⊆ viable R)
    (a : ∀ L : ℕ, 0<L → ∀ S : Finset V, S ⊆ T → (∀ w ∈ S, ht w ≤ L) →
      S.card ≤ 27*L^d)
    (f : V → ℕ) (e : ∀ w ∈ T, f w * ht w ^ d ≤ B) :
    ∑ w ∈ T, (f w:ℝ) ≤ 2*(27*2^d*(B:ℝ))*(1+Real.log ((2*R^2:ℕ):ℝ)) := by
  apply dyadic (by positivity) (fun w h => ht_pos.mpr (Count.nonzero (good_plane (c h)))) _
    _ (fun w h => viable_ht (c h))
  intro L l S s b u
  have h (w : V) (t : w ∈ S) : (f w:ℝ) ≤ (B:ℝ)*2^d/(L:ℝ)^d := by
    rw [le_div_iff₀ (by positivity)]
    have i := u w t
    have j : L ≤ ht w * 2 := by omega
    exact_mod_cast ((Nat.mul_le_mul_left (f w) (Nat.pow_le_pow_left j d)).trans
      (by rw [mul_pow,← mul_assoc];exact Nat.mul_le_mul_right _ (e w (s t))) :
      f w*L^d ≤ B*2^d)
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ 27*(L:ℝ)^d by
    exact_mod_cast a L l S s b) (show 0 ≤ (B:ℝ)*2^d by positivity)).trans_eq (by ring)

end
end Heal.Split.Random

/-! ## LocusR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


def threeOn (m N : ℕ) := (viable m).biUnion fun w =>
  crossSection N w ×ˢ crossSection m w ×ˢ crossSection m w

def twoOn (N : ℕ) (D : V) := ((viable N).filter (fun w => dot w D=0)).biUnion
  fun w => crossSection N w ×ˢ crossSection N w

theorem threeOn_bound {m N : ℕ} (a : m ≤ N) :
    ((threeOn m N).card:ℝ) ≤ 2*(27*2^3*((18:ℝ)^3*N^2*m^4))*
      (1+Real.log ((2*m^2:ℕ):ℝ)) := by
  let f (w : V) := (crossSection N w ×ˢ crossSection m w ×ˢ crossSection m w).card
  have u : (threeOn m N).card ≤ ∑ w ∈ viable m, f w := card_biUnion_le
  apply le_trans (Nat.cast_le.mpr u)
  rw [Nat.cast_sum]
  have b (w : V) (e : w ∈ viable m) : f w * ht w ^ 3 ≤ 18^3*N^2*m^4 := by
    unfold f
    rw [card_product,card_product]
    exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul (plane_size a e)
      (Nat.pow_le_pow_left (plane_size le_rfl e) 2)).trans_eq (by ring))
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    plane_sum (Subset.refl _) (fun _ v _ _ k => card_small v k) f b

theorem twoOn_bound {N : ℕ} {D : V} (h : D ≠ Count.zero) :
    ((twoOn N D).card:ℝ) ≤ 2*(27*2^2*((18:ℝ)^2*N^4))*
      (1+Real.log ((2*N^2:ℕ):ℝ)) := by
  let T := (viable N).filter fun w => dot w D=0
  let f (w : V) := (crossSection N w ×ˢ crossSection N w).card
  have u : (twoOn N D).card ≤ ∑ w ∈ T, f w := card_biUnion_le
  apply le_trans (Nat.cast_le.mpr u)
  rw [Nat.cast_sum]
  have b (w : V) (e : w ∈ T) : f w * ht w ^ 2 ≤ 18^2*N^4 := by
    unfold f
    rw [card_product]
    exact (le_of_eq (by ring)).trans
      ((Nat.pow_le_pow_left (plane_size le_rfl (mem_filter.mp e).1) 2).trans_eq (by ring))
  have l (L : ℕ) (p : 0<L) (S : Finset V) (s : S ⊆ T) (v : ∀ w ∈ S, ht w ≤ L) :
      S.card ≤ 27*L^2 :=
    (section_crude h p v (fun _ a => (mem_filter.mp (s a)).2)).trans
      (Nat.mul_le_mul_right _ (by norm_num))
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    plane_sum (filter_subset _ _) l f b

end
end Heal.Split.Random

/-! ## JumpR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


def strong (Y : Mat) :=
  det Y=0 ∧ ¬ parallel (diff (Y 1) (Y 0)) (diff (Y 2) (Y 0))

lemma strong.inj {Y : Mat} (a : strong Y) : Function.Injective Y := by
  intro i k h
  by_contra l
  apply a.2
  have e : Y 0=Y 1 ∨ Y 0=Y 2 ∨ Y 1=Y 2 := by
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 k with rfl|rfl|rfl <;>
      first | exact (l rfl).elim | exact Or.inl h | exact Or.inl h.symm |
        exact Or.inr (Or.inl h) | exact Or.inr (Or.inl h.symm) |
        exact Or.inr (Or.inr h) | exact Or.inr (Or.inr h.symm)
  rcases e with e|e|e <;> simp [e,parallel,dep,diff]

lemma repair {u v w z : V} (a : u=v) (e : diff w u = diff z v) : w=z := by
  rw [a] at e
  simp only [diff,Col.mk.injEq,sub_left_inj] at e
  exact col_ext e.1 e.2.1 e.2.2

lemma all_dot {X : Mat} (a : det X=0) (i j k : Fin 3) :
    dot (cross3 (X i) (X j)) (X k) = 0 := by
  have l := all_triples ((det_tr X).trans a) i j k
  rwa [tr_tr] at l

variable {r : ℕ} [hr : Fact r.Prime]
variable (s : Params r) (t : Code r) (j : Site) (p : Row (Point (ZMod r)))

def jump (v : Seed s j) (i k : Fin 3) : V :=
  ⟨((v.2 k).1.val:ℤ)-(v.2 i).1.val,((v.2 k).2.1.val:ℤ)-(v.2 i).2.1.val,
    ((v.2 k).2.2.val:ℤ)-(v.2 i).2.2.val⟩

lemma jump_size (v : Seed s j) (i k : Fin 3) : ht (jump s j v i k) ≤ s.m j := by
  have a : slots j (s.m j) ≤ s.m j := by unfold slots;split;exact s.pos _;exact le_rfl
  rw [ht_le]
  simp only [jump]
  omega

lemma jump_eq (v : Seed s j) {i k : Fin 3} (a : coord j (p i)=coord j (p k)) :
    diff (draw s t j p v k) (draw s t j p v i) = scaleCol (r:ℤ) (jump s j v i k) := by
  simp only [draw,Params.raw,a,diff,scaleCol,jump,lift,Nat.cast_add,Nat.cast_mul,Col.mk.injEq]
  constructor
  · ring
  constructor <;> ring

lemma draw_size (v : Seed s j) (i : Fin 3) : ht (draw s t j p v i) ≤ r*s.m j := by
  let y := vary t (fun _ => v.1)
  have a := s.raw_le y j (coord j (p i)) (v.2 i)
  have b := s.raw_u y j (coord j (p i)) (v.2 i)
  have c := s.raw_v y j (coord j (p i)) (v.2 i)
  rw [← Nat.cast_mul,← Int.natCast_natAbs] at a b c
  rw [ht_le]
  exact ⟨Int.ofNat_le.mp a,Int.ofNat_le.mp b.le,Int.ofNat_le.mp c.le⟩

end
end Heal.Split.Random

/-! ## FixedR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


lemma shift_plane {x y z D E : V} {r : ℤ} (h : r ≠ 0)
    (a : diff y x=scaleCol r D) (b : diff z x=scaleCol r E)
    (e : ¬ parallel (diff y x) (diff z x)) (u : dot (cross3 y z) x=0) :
    ¬ parallel D E ∧ dot (cross3 D E) x=0 := by
  have v : cross3 (diff y x) (diff z x) = scaleCol (r^2) (cross3 D E) := by
    rw [a,b]
    apply col_ext <;> simp only [cross3,scaleCol] <;> ring
  constructor
  · intro p
    rw [zero_cross.mpr p] at v
    apply e
    rw [← zero_cross,v]
    simp [scaleCol,Count.zero]
  apply mul_left_cancel₀ (pow_ne_zero 2 h)
  rw [mul_zero,show r^2 * dot (cross3 D E) x = dot (scaleCol (r^2) (cross3 D E)) x by
    unfold dot scaleCol;ring,← v]
  simp only [dot,diff,cross3] at u ⊢
  linear_combination u

variable {r : ℕ} [hr : Fact r.Prime]
variable (s : Params r) (t : Code r) (j : Site) (p : Row (Point (ZMod r)))

def hits := univ.filter fun v => strong (draw s t j p v)
def base3 (v : Seed s j) := (draw s t j p v 0,jump s j v 0 1,jump s j v 0 2)
lemma col_size : Fintype.card (Col (ZMod r)) = r^3 := by
  rw [Fintype.card_congr asTriple,Fintype.card_prod,Fintype.card_prod,ZMod.card]
  ring

theorem fixed_hits {S : Finset (ZMod r)} (a : Alphabet S) (b : ∀ i, Grid S (p i))
    (u : Equal3 (fun i => coord j (p i))) (l : ¬ flat j) :
    (hits s t j p).card ≤ (threeOn (s.m j) (r*s.m j)).card * r^3 := by
  let F := threeOn (s.m j) (r*s.m j) ×ˢ (univ : Finset (Col (ZMod r)))
  suffices d : (hits s t j p).card ≤ F.card by unfold F at d; rwa [
    card_product,card_univ,col_size] at d
  apply card_le_card_of_injOn (fun v => (base3 s t j p v,extra s j v))
  · intro v h
    obtain ⟨y,z⟩ := (mem_filter.mp h).2
    obtain ⟨i,k⟩ := shift_plane (by exact_mod_cast hr.out.ne_zero : (r:ℤ)≠0)
      (jump_eq s t j p v u.1) (jump_eq s t j p v u.2) z ((scalar _).symm.trans y)
    obtain ⟨w,e,m,n,g⟩ := make_plane (jump_size ..) (jump_size ..) i k
    exact mem_product.mpr ⟨mem_biUnion.mpr ⟨w,e,mem_product.mpr ⟨mem_crossSection.mpr
      ⟨draw_size ..,g⟩,mem_product.mpr ⟨mem_crossSection.mpr ⟨jump_size ..,m⟩,
      mem_crossSection.mpr ⟨jump_size ..,n⟩⟩⟩⟩,mem_univ _⟩
  intro v _ w _ e
  simp only [base3,Prod.mk.injEq] at e
  apply same_seed s t j p a b _ e.2 l
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · exact e.1.1
  · apply repair e.1.1
    rw [jump_eq s t j p v u.1,jump_eq s t j p w u.1,e.1.2.1]
  apply repair e.1.1
  rw [jump_eq s t j p v u.2,jump_eq s t j p w u.2,e.1.2.2]

end
end Heal.Split.Random

/-! ## ChangedR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


lemma cross_jump {x y z D : V} {r : ℤ} (h : r ≠ 0)
    (a : diff y x=scaleCol r D) (u : dot (cross3 x z) y = 0) : dot (cross3 x z) D=0 := by
  apply mul_left_cancel₀ h
  rw [mul_zero,show r * dot (cross3 x z) D = dot (cross3 x z) (scaleCol r D) by
    unfold dot scaleCol;ring,← a,dot_sub,u]
  unfold dot cross3
  ring

variable {r : ℕ} [hr : Fact r.Prime]
variable (s : Params r) (t : Code r) (j : Site) (p : Row (Point (ZMod r)))

lemma independent_draw {S : Finset (ZMod r)} (a : Alphabet S) (b : ∀ i, Grid S (p i))
    {i k : Fin 3} (c : coord j (p i) ≠ coord j (p k)) (v : Seed s j) :
    ¬ parallel (draw s t j p v i) (draw s t j p v k) := by
  intro e
  have h := cast_parallel r e
  rw [val_eq,val_eq] at h
  exact c (ratio_sep a s.thirty _ ((b i).atSite j) ((b k).atSite j) ((mix j v.1).minor h))

def groupD (i l : Fin 3) (D : V) := (hits s t j p).filter fun v => jump s j v i l=D

lemma group_size {S : Finset (ZMod r)} (a : Alphabet S) (b : ∀ i, Grid S (p i))
    {i l k : Fin 3} (e : i ≠ l) (f : i ≠ k) (g : l ≠ k)
    (u : coord j (p i) = coord j (p l)) (c : coord j (p i) ≠ coord j (p k))
    (q : ¬flat j) (D : V) :
    (groupD s t j p i l D).card ≤ (twoOn (r*s.m j) D).card := by
  apply card_le_card_of_injOn (fun v => (draw s t j p v i,draw s t j p v k))
  · intro v h
    obtain ⟨d,m⟩ := mem_filter.mp h
    have z := (mem_filter.mp d).2.1
    have y := cross_jump (by exact_mod_cast hr.out.ne_zero : (r:ℤ) ≠ 0)
      (jump_eq s t j p v u) (all_dot z i k l)
    obtain ⟨w,h',m',n',j'⟩ := make_plane (draw_size ..) (draw_size ..)
      (independent_draw s t j p a b c v) y
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨h',m ▸ j'⟩,mem_product.mpr
      ⟨mem_crossSection.mpr ⟨draw_size ..,m'⟩,mem_crossSection.mpr ⟨draw_size ..,n'⟩⟩⟩
  intro v h w d z
  simp only [Prod.mk.injEq] at z
  apply different_seed s t j p a b c _ (by simp [dummy,q])
  funext o
  have m : o=i ∨ o=l ∨ o=k := by omega
  rcases m with rfl|rfl|rfl
  · exact z.1
  · apply repair z.1
    rw [jump_eq s t j p v u,jump_eq s t j p w u,(mem_filter.mp h).2,(mem_filter.mp d).2]
  exact z.2

theorem changed_hits {S : Finset (ZMod r)} (a : Alphabet S) (b : ∀ i, Grid S (p i))
    {i l k : Fin 3} (e : i ≠ l) (f : i ≠ k) (g : l ≠ k)
    (u : coord j (p i) = coord j (p l)) (c : coord j (p i) ≠ coord j (p k))
    (q : ¬flat j) :
    ((hits s t j p).card:ℝ) ≤ 27*(s.m j:ℝ)^3 *
      (2*(27*2^2*((18:ℝ)^2*(↑(r*s.m j:ℕ):ℝ)^4))*(1+Real.log ((2*(r*s.m j)^2:ℕ):ℝ))) := by
  let H := hits s t j p
  let F := fun v => jump s j v i l
  let T := H.image F
  let C := 2*(27*2^2*((18:ℝ)^2*(↑(r*s.m j:ℕ):ℝ)^4))*(1+Real.log ((2*(r*s.m j)^2:ℕ):ℝ))
  have d (D : V) (y : D ∈ T) : ((groupD s t j p i l D).card:ℝ) ≤ C := by
    apply (Nat.cast_le.mpr (group_size s t j p a b e f g u c q D)).trans
    apply twoOn_bound
    obtain ⟨v,h,rfl⟩ := mem_image.mp y
    intro x
    have z := jump_eq s t j p v u
    change jump s j v i l=Count.zero at x
    rw [x] at z
    exact e (((mem_filter.mp h).2.inj (diff_eq.mp (z.trans (by simp [scaleCol,Count.zero])))).symm)
  have m : T.card ≤ 27*s.m j^3 := by
    apply card_small (s.pos j)
    intro w h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact jump_size ..
  have p' := s.rmpos j
  have pos : (0:ℝ) ≤ Real.log ((2*(r*s.m j)^2:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*(r*s.m j)^2 from Nat.one_le_iff_ne_zero.mpr
      (by positivity)))
  have b' : 0 ≤ C := by unfold C;positivity
  have v : H.card = ∑ w ∈ T, (groupD s t j p i l w).card := by
    simpa only [sum_const,smul_eq_mul,mul_one] using sum_over H F (fun _ => 1)
  rw [show hits s t j p = H from rfl,v,Nat.cast_sum]
  apply (sum_le_sum d).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast m) b'

end
end Heal.Split.Random

/-! ## ScaleR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


lemma log_ge {r : ℕ} (u : 30 < r) : 1 ≤ Real.log (r:ℝ) := by
  have b := Real.log_le_log (by norm_num : (0:ℝ)<2^3)
    (by exact_mod_cast (show 2^3 ≤ r by omega) : (2:ℝ)^3≤r)
  rw [Real.log_pow] at b
  norm_num at b
  linarith [Progression.log_two]

lemma log_plane {r N : ℕ} (u : 30 < r) (p : 0<N) (v : N ≤ r*r) :
    1+Real.log ((2*N^2:ℕ):ℝ) ≤ 6*Real.log r := by
  have l : 2*N^2 ≤ r^5 := (Nat.mul_le_mul (by omega : 2≤r)
    (Nat.pow_le_pow_left v 2)).trans_eq (by ring)
  have e := Real.log_le_log (by positivity : (0:ℝ)< ((2*N^2:ℕ):ℝ))
    (by exact_mod_cast l : ((2*N^2:ℕ):ℝ) ≤ (r:ℝ)^5)
  rw [Real.log_pow] at e
  norm_num at e ⊢
  linarith [log_ge u]

def coefficient : ℝ := 100000000

lemma coord_repeat {r : ℕ} [Fact r.Prime] {p : Row (Point (ZMod r))}
    (v : vand (xs p)=0 ∧ vand (ys p)=0) (j : Site) :
    vand (fun i => coord j (p i))=0 := by
  by_cases e : side j
  · simpa only [coord,e,if_true,ys] using v.2
  simpa only [coord,e,if_false,xs] using v.1

lemma pattern3 {K : Type} [Field K] {y : Row K} (g : vand y=0) (w : ¬Equal3 y) :
    ∃ i l k, i≠l ∧ i≠k ∧ l≠k ∧ y i=y l ∧ y i ≠ y k := by
  obtain ⟨i,l,a,e⟩ := (vand_zero _).mp g
  obtain ⟨k,b,c⟩ := remaining (i:=i) (j:=l)
  have d : ∃ i j, y i ≠ y j := by
    by_contra! h
    exact w ⟨h 0 1,h 0 2⟩
  exact ⟨i,l,k,a,b,c,e,different d a b c e⟩

variable {r : ℕ} [hr : Fact r.Prime]
variable (s : Params r) (t : Code r) (j : Site) (p : Row (Point (ZMod r)))

theorem local_active {S : Finset (ZMod r)} (a : Alphabet S) (b : ∀ i, Grid S (p i))
    (h : vand (xs p)=0 ∧ vand (ys p)=0) (q : ¬ flat j) (y : s.m j ≤ r) :
    ((hits s t j p).card:ℝ) ≤ coefficient * (r:ℝ)^5 * (s.m j:ℝ)^6 * Real.log r := by
  have u := s.large
  have w : 0 ≤ Real.log r := by linarith [log_ge u]
  have f : s.m j ≤ r*s.m j := Nat.le_mul_of_pos_left _ hr.out.pos
  have v := Nat.mul_le_mul_left r y
  by_cases e : Equal3 (fun i => coord j (p i))
  · have k := threeOn_bound f
    have g := log_plane u (s.pos j) (f.trans v)
    apply (Nat.cast_le.mpr (fixed_hits s t j p a b e q)).trans
    rw [Nat.cast_mul,Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_right (k.trans
      (mul_le_mul_of_nonneg_left g (by positivity))) (by positivity : (0:ℝ)≤(r:ℝ)^3)).trans
    rw [Nat.cast_mul]
    unfold coefficient
    ring_nf
    gcongr;norm_num
  obtain ⟨i,l,k,d,g,m,t',x⟩ := pattern3 (coord_repeat h j) e
  apply (changed_hits s t j p a b d g m t' x q).trans
  have z := log_plane u (s.rmpos j) v
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (by positivity))
    (by positivity)).trans
  rw [Nat.cast_mul]
  have c : (s.m j:ℝ) ≤ r := by exact_mod_cast y
  unfold coefficient
  calc
    _ = 11337408 * (r:ℝ)^4 * (s.m j:ℝ)^6 * Real.log r * s.m j := by ring
    _ ≤ 100000000 * (r:ℝ)^4 * (s.m j:ℝ)^6 * Real.log r * r := by gcongr;norm_num
    _ = _ := by ring

end
end Heal.Split.Random

/-! ## BridgeR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


lemma hot_geometry {K : Type} [Field K] {X : Frame K}
    (h : Act.hot X) (z : X 0 ≠ ⟨0,0,0⟩)
    (d : ∀ i, parallel (X 0) (X i) → X 0=X i) :
    ¬ parallel (gap (X 1) (X 0)) (gap (X 2) (X 0)) := by
  intro f
  by_cases v : parallel (X 0) (X 1)
  · have u := d 1 v
    by_cases l : parallel (X 0) (X 2)
    · exact Act.cold_constant z ⟨u,d 2 l⟩ h
    obtain ⟨y,k⟩ := finish_pair l
    obtain ⟨q,a,b,_⟩ := interpolate (by rw [k];exact one_ne_zero : det ![X 0,X 2,y]≠0) 1 1 0
    apply Act.no_hot q _ h
    intro i
    rcases cases3 i with rfl|rfl|rfl
    · exact a
    · rwa [←u]
    exact b
  obtain ⟨y,k⟩ := finish_pair v
  obtain ⟨q,a,b,_⟩ := interpolate (by rw [k];exact one_ne_zero : det ![X 0,X 1,y]≠0) 1 1 0
  have e : gap (X 1) (X 0) ≠ ⟨0,0,0⟩ := fun r =>
    v (by rw [gap_zero.mp r];exact parallel_self _)
  have l (x : Col K) : dot q (gap x (X 0)) = dot q x-1 := by
    rw [← a]
    simp only [gap,dot]
    ring
  have w := line_zero e f (show dot q (gap (X 1) (X 0))=0 by rw [l,b,sub_self])
  rw [l] at w
  apply Act.no_hot q _ h
  intro i
  rcases cases3 i with rfl|rfl|rfl
  · exact a
  · exact b
  exact sub_eq_zero.mp w

lemma stretch_diff {q : ℕ} {x y z : V} (c : ZMod q)
    (h : parallel (diff y x) (diff z x)) :
    parallel (gap (stretch c (cast q y)) (stretch c (cast q x)))
      (gap (stretch c (cast q z)) (stretch c (cast q x))) := by
  obtain ⟨⟨a,b⟩,d⟩ := cast_parallel q h
  simp only [gap,stretch,cast,diff,Int.cast_sub] at a b d ⊢
  refine ⟨⟨a,?_⟩,?_⟩
  · linear_combination c*b
  linear_combination c*d

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r) (x : D.Sources)

lemma every_det (y : D.chosenDet x = 0) (j : Site) : det (values D x j)=0 := by
  letI : Fact (D.s.P j).Prime := ⟨D.s.prime j⟩
  let f := D.s.J D.t (D.inputs x) (D.noise x)
  have g := D.s.signed_mod f j
  rw [show D.s.signed f=0 from y,Int.cast_zero] at g
  have l := D.s.J_size D.t (D.inputs x) (D.noise x) j
  change f j=0
  change 30*|f j| < (D.s.P j:ℤ) at l
  exact short_multiple ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    ((mul_eq_zero.mp g.symm).resolve_left (D.s.own j))) (by omega)

lemma strong_site (a : Act.allowed D x) (j : Site) (h : Act.active D x (some j)) :
    strong (values D x j) := by
  letI : Fact (D.s.P j).Prime := ⟨D.s.prime j⟩
  have b (i) : Act.frame D x (some j) i =
      stretch (D.s.co j:ZMod (D.s.P j)) (cast (D.s.P j) (values D x j i)) :=
    (D.s.realizes D.t (D.inputs x) (D.noise x) i).2 j
  refine ⟨every_det D x a.2 j,?_⟩
  intro v
  apply hot_geometry h (every_column D x 0 (some j)) (Act.same_column D x a.1 _ 0)
  rw [b,b,b]
  exact stretch_diff _ v

lemma flat_det (y : D.chosenDet x=0) (j : Site) (v : flat j) :
    straight D.s D.t (D.inputs x) j (D.noise x j) := by
  have z := every_det D x y j
  have a (i) : (values D x j i).a=1 := D.s.raw_fixed D.t j v _ _
  simp only [det,alt,a] at z
  change ((values D x j 1).u-(values D x j 0).u)*((values D x j 2).v-(values D x j 0).v) =
    ((values D x j 2).u-(values D x j 0).u)*((values D x j 1).v-(values D x j 0).v)
  linear_combination z

end
end Heal.Split.Random

/-! ## FactorR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


def scaleCost : ℝ := 1 + 23040*coefficient*4
def weightAt (r m : ℕ) (j : Site) : ℝ :=
  if flat j then (priceFactor r:ℝ)/(m:ℝ)^2 else scaleCost*(r:ℝ)^2 * Real.log r

variable {r : ℕ} [hr : Fact r.Prime]
variable (s : Params r) (t : Code r) (j : Site) (p : Row (Point (ZMod r)))

def localFee (v : Seed s j) : ℝ :=
  if flat j then yes (straight s (vary t (fun _ => v.1)) p j v.2)
  else 1 + s.P j * yes (strong (draw s t j p v))

lemma fee_nn (v : Seed s j) : 0 ≤ localFee s t j p v := by
  unfold localFee
  split
  · exact yes_nn _
  exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (yes_nn _))

lemma seed_pos : 0 < Fintype.card (Seed s j) := by
  have a : 0 < r := hr.out.pos
  have b := s.pos j
  have d : 0 < s.size j := by unfold Params.size slots;split <;> positivity
  have h := seed_size s j
  have v : 0<4*Fintype.card (Seed s j) := lt_of_lt_of_le (by positivity) h
  omega

lemma straight_avg (b : s.m j ≤ r) (a : flat j) :
    avg (localFee s t j p) ≤ (priceFactor r:ℝ)/(s.m j:ℝ)^2 := by
  have h : 0 < s.size j := by have := s.pos j;unfold Params.size slots;rw [if_pos a];positivity
  have q := s.pos j
  rw [avg_prod]
  apply avg_le_const
  intro g
  simp only [localFee,if_pos a]
  rw [avg_yes,row_card,s.card_digit]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast straight_count s (vary t (fun _ => g)) p j b

lemma local_mean {S : Finset (ZMod r)} (a : Alphabet S) (b : ∀ i, Grid S (p i))
    (h : vand (xs p)=0 ∧ vand (ys p)=0) (u : Uniform s (width r)) :
    avg (localFee s t j p) ≤ weightAt r (width r) j := by
  by_cases e : flat j
  · rw [weightAt,if_pos e,← u.same j]
    exact straight_avg s t j p ((u.same j).le.trans u.le) e
  have v : r^6*width r^9 ≤ 4*Fintype.card (Seed s j) := by
    have x := seed_size s j
    rw [(u.sizes _).1,dim,if_neg e,← pow_mul] at x
    exact x
  haveI : Nonempty (Seed s j) := Fintype.card_pos_iff.mp (seed_pos s j)
  unfold localFee
  simp only [weightAt,if_neg e]
  rw [avg_add,avg_const,avg_mul,avg_yes]
  have f := local_active s t j p a b h e ((u.same j).le.trans u.le)
  rw [u.same] at f
  have y := u.bounded j
  rw [(u.sizes _).2,dim,if_neg e] at y
  have k : (s.P j:ℝ) ≤ 23040*((r:ℝ)*width r)^3 := by exact_mod_cast y
  have g : (r:ℝ)^6*(width r:ℝ)^9 ≤ 4*(Fintype.card (Seed s j):ℝ) := by exact_mod_cast v
  have z := log_ge s.large
  have w : 0 ≤ Real.log r := by linarith
  have x : 0 ≤ coefficient := by unfold coefficient;positivity
  have i : 1 ≤ (r:ℝ)^2 * Real.log r :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hr.out.pos)) z
  refine (add_le_add i (show _ ≤ (23040*coefficient*4)*r^2*Real.log r from ?_)).trans_eq (by unfold scaleCost;ring)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply (mul_le_mul k f (by positivity) (by positivity)).trans
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left g
    (by positivity : 0 ≤ 23040*coefficient*(r:ℝ)^2*Real.log r)).trans_eq (by ring))

end
end Heal.Split.Random

/-! ## CombinedR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → Type}
  [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]

def together : ((∀ i, α i) × (∀ i, β i)) ≃ (∀ i, α i × β i) where
  toFun p i := (p.1 i,p.2 i)
  invFun f := (fun i => (f i).1,fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma avg_pi (f : ∀ i, α i → ℝ) :
    avg (fun x : ∀ i, α i => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp only [avg,Fintype.card_pi,Nat.cast_prod,prod_div_distrib,Fintype.prod_sum]

lemma paired (f : ∀ i, α i × β i → ℝ) :
    avg (fun x : ∀ i, α i => avg (fun y : ∀ i, β i => ∏ i, f i (x i,y i))) =
    ∏ i, avg (f i) := by
  rw [← avg_pi,← avg_equiv together,avg_prod]
  rfl
end

def ceilingA : ℝ := ((↑(6*DivMean.multiplier 68:ℕ)):ℝ)^4 * 68^4 * scaleCost^3

set_option maxRecDepth 4600 in
set_option maxHeartbeats 800000 in
lemma absorb_active {r m w x : ℝ} (v : 1≤r) (y : 0≤m) (u : r^16 ≤ m^17)
    (b : w^68 ≤ x^68*r^4) :
    w^4 * r^6 * Real.log r^4 ≤ x^4*68^4*m^7 := by
  have n := Real.log_nonneg v
  have t : 0<r := zero_lt_one.trans_le v
  have j : Real.log r^68 ≤ 68^68*r := by
    simpa only [Nat.cast_ofNat] using log_pow v (by decide : 0<68)
  have k : r^107 ≤ (m^17)^7 :=
    (pow_le_pow_right₀ v (show 107 ≤ 16*7 by norm_num)).trans
      (by rw [pow_mul];exact pow_le_pow_left₀ (by positivity) u 7)
  apply le_of_pow_le_pow_left₀ (by decide : (17:ℕ)≠0) (by positivity)
  calc
    _ = w^68 * r^102 * Real.log r^68 := by ring
    _ ≤ (x^68*r^4)*r^102*(68^68*r) := by gcongr
    _ = x^68 * 68^68 * r^107 := by ring
    _ ≤ x^68 * 68^68 * (m^17)^7 := mul_le_mul_of_nonneg_left k (by positivity)
    _ = _ := by ring

lemma sites_aux {r m : ℕ} (u : 30 < r) (a : r^16 ≤ m^17) (p : 0<m)
    (x : ℝ) (v' : (priceFactor r:ℝ)^68 ≤ x^68 * (r:ℝ)^4) :
    (m:ℝ)*(∏ j, weightAt r m j)*Real.log r ≤ x^4*68^4*scaleCost^3 := by
  let w := (priceFactor r:ℝ)/(m:ℝ)^2
  let y := scaleCost*(r:ℝ)^2*Real.log r
  have h : (∏ j, weightAt r m j) = w^4*y^3 := by
    simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,prod_empty,mul_one]
    change w*(w*(y*(w*(w*(y*y))))) = _
    ring
  have v : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have e := absorb_active (m:=↑m) (x:=x) (w:=↑(priceFactor r)) v
    (by positivity) (by exact_mod_cast a) v'
  have z : 0≤scaleCost := by unfold scaleCost coefficient;positivity
  rw [h]
  calc
    _ = ((priceFactor r:ℝ)^4 * (r:ℝ)^6 * Real.log r^4) * scaleCost^3 / (m:ℝ)^7 := by
      unfold w y
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ)≤scaleCost^3)).trans_eq
        (by ring))

lemma all_sites {r m : ℕ} (u : 30 < r) (a : r^16 ≤ m^17) (p : 0<m) :
    (m:ℝ)*(∏ j, weightAt r m j)*Real.log r ≤ ceilingA := by
  have b : (priceFactor r:ℝ)^68 ≤ ((↑(6*DivMean.multiplier 68:ℕ)):ℝ)^68 * (r:ℝ)^4 :=
    by exact_mod_cast price_limit (by decide) (by omega : 0<r)
  exact sites_aux u a p _ b

end
end Heal.Split.Random

/-! ## CoupleR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def turn (f : Blocks r) : Scheme r := { D with t:=vary D.t f }
def ok (p : Row (Point (ZMod r))) := vand (xs p)=0 ∧ vand (ys p)=0
def price (p : Row (Point (ZMod r))) (f : Blocks r) (w : D.s.Noise) :=
  ∏ j, localFee D.s D.t j p (f j,w j)

lemma price_nn (p : Row (Point (ZMod r))) (f : Blocks r) (w : D.s.Noise) :
    0 ≤ price D p f w := prod_nonneg fun _ _ => fee_nn .. 

lemma active_domination (f : Blocks r) (x : D.Sources) :
    Act.feeHot (turn D f) x ≤ if ok (D.inputs x) then price D (D.inputs x) f (D.noise x)
      else 0 := by
  rw [Act.feeHot]
  split
  · rename_i h
    have b : ok (D.inputs x) := ⟨h.1.2.1,h.1.2.2.1⟩
    rw [if_pos b,Act.ordinary_product _ _ h.1,Nat.cast_prod]
    apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro j _
    unfold Act.multiplier localFee
    by_cases a : flat j
    · rw [if_neg (Act.flat_cold _ _ j a),if_pos a,Nat.cast_one]
      exact (yes_of (flat_det _ _ h.2 j a)).ge
    rw [if_neg a]
    split
    · rename_i y
      change _ ≤ 1 + _ * yes (strong (values (turn D f) x j))
      rw [yes_of (strong_site _ _ h j y),mul_one]
      exact le_add_of_nonneg_left zero_le_one
    rw [Nat.cast_one]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (yes_nn _))
  split
  · exact price_nn ..
  exact le_rfl

lemma joint_price {p : Row (Point (ZMod r))} (a : ∀ i, Grid D.S (p i)) (b : ok p) :
    avg (fun f => avg (price D p f)) ≤ ∏ j, weightAt r (width r) j := by
  rw [show avg (fun f => avg (price D p f)) =
      ∏ j, avg (localFee D.s D.t j p) from
    paired (α:=fun _ => Block (ZMod r)) (β:=fun j => Row (D.s.Digit j))
      (fun j => localFee D.s D.t j p)]
  exact prod_le_prod (fun _ _ => avg_nn (fun _ => fee_nn ..))
    (fun _ _ => local_mean _ _ _ _ D.a a b D.u)

end
end Heal.Split.Random

/-! ## AggregateR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


lemma avg_total {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (f : α → β → ℝ) :
    avg (fun i => ∑ j, f i j) = avg (fun i => avg (f i)) * Fintype.card β := by
  rw [← avg_right]
  apply avg_congr
  intro i
  rw [avg,div_mul_cancel₀ _ (by positivity)]

lemma ceiling_nn : 0 ≤ ceilingA := by
  unfold ceilingA scaleCost coefficient
  positivity

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def billed (p : Row (Point (ZMod r))) (f : Blocks r) (w : D.s.Noise) : ℝ :=
  if ok p then price D p f w else 0

lemma noise_positive : Nonempty D.s.Noise := by
  rw [← Fintype.card_pos_iff,DivMean.noise_card,D.u.volume]
  exact pow_pos (pow_pos D.u.pos _) _

lemma label_price {p : Row (Point (ZMod r))} (v : ∀ i, Grid D.S (p i)) :
    (width r:ℝ)*avg (fun f => ∑ w, billed D p f w) * Real.log r ≤
    ceilingA * DivMean.basicCost D.s p := by
  have c := ceiling_nn
  by_cases t : ok p
  · haveI := noise_positive D
    have y : 0 ≤ Real.log r := zero_le_one.trans (log_ge D.s.large)
    simp only [billed,if_pos t]
    rw [avg_total (price D p),DivMean.noise_card]
    have z : D.s.F^3 ≤ DivMean.basicCost D.s p := by
      rw [DivMean.basicCost,expense,expense,if_pos t.1,if_pos t.2]
      unfold premium
      split_ifs <;> try simp only [mul_one]
      all_goals first | exact le_rfl |
        exact Nat.le_mul_of_pos_right _ hr.out.pos |
        exact (Nat.le_mul_of_pos_right _ hr.out.pos).trans (Nat.le_mul_of_pos_right _ hr.out.pos)
    have e := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (joint_price D v t) (Nat.cast_nonneg (α:=ℝ) (width r))) y).trans
        (all_sites D.s.large D.u.enough D.u.pos)
    exact (le_of_eq (by ring)).trans (mul_le_mul e (Nat.cast_le.mpr z) (by positivity) c)
  simp only [billed,if_neg t,sum_const_zero,avg,zero_div,mul_zero,zero_mul]
  exact mul_nonneg c (Nat.cast_nonneg _)

def wholeActive : ℝ := ceilingA*8554^2

set_option maxHeartbeats 900000 in
theorem joint_active :
    (r:ℝ)^2 * avg (fun f => Act.activePart (turn D f)) ≤ wholeActive * D.size := by
  have y : 0 ≤ Real.log r := zero_le_one.trans (log_ge D.s.large)
  have z (f : Blocks r) :
      Act.activePart (turn D f) ≤ (width r:ℝ)*
        (∑ a : Row ↥D.S, ∑ b : Row ↥D.S, ∑ w, billed D (labels a b) f w)*Real.log r := by
    unfold Act.activePart
    apply mul_le_mul_of_nonneg_right _ y
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (∑ x : D.Sources, Act.feeHot (turn D f) x) ≤ _
    rw [← Equiv.sum_comp (DivMean.perm D).symm,Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_le_sum
    intro c _
    apply sum_le_sum
    intro d _
    apply sum_le_sum
    intro w _
    exact active_domination D f ((DivMean.perm D).symm ((c,d),w))
  have a := avg_mono z
  rw [avg_right,avg_mul,avg_sum] at a
  simp only [avg_sum] at a
  simp only [mul_sum,sum_mul] at a
  have e := sum_le_sum (s:=univ) fun c _ => sum_le_sum (s:=univ) fun d _ =>
    label_price D (p:=labels c d) (fun i => ⟨(c i).property,(d i).property⟩)
  simp only [avg_sum,mul_sum,sum_mul] at e
  apply (mul_le_mul_of_nonneg_left (a.trans e) (sq_nonneg (r:ℝ))).trans
  have b : (r:ℝ)^2 * DivMean.unitSum D ≤ 8554^2*(D.size:ℝ) := by exact_mod_cast DivMean.units D
  simp only [← mul_sum,← Nat.cast_sum]
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left b ceiling_nn).trans_eq (by unfold wholeActive;ring)

end
end Heal.Split.Random

/-! ## WrapR -/

namespace Heal.Split.Random
open Finset Action Count Sample Large Ex
open scoped Classical
noncomputable section


lemma avg_witness {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ x, f x ≤ avg f := by
  obtain ⟨x,_,a⟩ := exists_min_image univ f univ_nonempty
  exact ⟨x,avg_const_le (fun y => a y (mem_univ y))⟩

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def zeroAverage := avg (fun f => Act.zeroPart (turn D f))

lemma active_nn (f : Blocks r) : 0 ≤ Act.activePart (turn D f) := by
  have y : 0 ≤ Real.log r := zero_le_one.trans (log_ge D.s.large)
  exact mul_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => Act.feeHot_nn ..)) y

lemma zero_nn (f : Blocks r) : 0 ≤ Act.zeroPart (turn D f) := by
  unfold Act.zeroPart
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro n _
  unfold Act.zeroSlice ticket factorH
  split_ifs <;> positivity

lemma choose_turn {C : ℝ} (u : (r:ℝ)^2 * zeroAverage D ≤ C*D.size) :
    ∃ f : Blocks r,
      (r:ℝ)^2 * Act.activePart (turn D f) ≤ (wholeActive+C) * D.size ∧
      (r:ℝ)^2 * Act.zeroPart (turn D f) ≤ (wholeActive+C) * D.size := by
  obtain ⟨f,a⟩ := avg_witness (fun f => Act.activePart (turn D f)+Act.zeroPart (turn D f))
  rw [avg_add] at a
  have l := mul_le_mul_of_nonneg_left a (sq_nonneg (r:ℝ))
  rw [mul_add,mul_add] at l
  have b := l.trans ((add_le_add (joint_active D) u).trans_eq (add_mul ..).symm)
  exact ⟨f,(le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (zero_nn D f))).trans b,
    (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (active_nn D f))).trans b⟩

def ZeroSupply := ∃ C : ℝ, 0<C ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ h : Fact r.Prime, r%3=1 → ∃ D : @Scheme r h,
      (r:ℝ)^2 * zeroAverage D ≤ C*D.size

theorem from_zero (u : ZeroSupply) :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Select.Config n (K * Select.target n) := by
  obtain ⟨C,c,r₀,z⟩ := u
  have p : 0<wholeActive+C :=
    add_pos_of_nonneg_of_pos (mul_nonneg ceiling_nn (by norm_num)) c
  apply Act.from_two
  refine ⟨wholeActive+C,wholeActive+C,p,p,r₀,?_⟩
  intro r a h b
  obtain ⟨D,e⟩ := z r a h b
  obtain ⟨f,l⟩ := choose_turn D e
  exact ⟨turn D f,l⟩

end
end Heal.Split.Random

/-! ## ZMenu -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


open Shell

variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

include D in
lemma start_ok : 23040 ≤ r := by
  have y := (max_le_iff.mp D.large).1
  omega

abbrev Supply (r : ℕ) := Progression.Tuple r (width r)

def choice (z : Supply r) := params (start_ok D) D.u.pos D.u.le z

lemma new_uniform (z : Supply r) : Uniform (choice D z) (width r) :=
  params_uniform _ _ _ D.u.enough z

def assemble (z : Supply r) : Scheme r :=
  let s := choice D z
  let u := new_uniform D z
  let y := (L_small u D.large).trans D.lower
  let a := (Nat.le_self_pow (by decide : (34:ℕ)≠0) r).trans_lt D.lower
  let c (n : ℕ) (h : 0<n) (k : n<D.q) : Nat.Coprime D.q n :=
    D.prime.coprime_iff_not_dvd.mpr (fun t => (not_le.mpr k) (Nat.le_of_dvd h t))
  { D with s:=s, u:=u, window:=y, coprime:=(c r hr.out.pos a).mul_right (c s.L s.Lpos y) }

def sourceAvg := avg (fun z => zeroAverage (assemble D z))

def modulus (r : ℕ) := 23040^7 * r * (r*width r)^17
def ceiling (r : ℕ) := r^143

def eligibleN (r : ℕ) := (box (ceiling r)).filter fun n =>
  Prim n ∧ Large.sigma n=0 ∧ support3 n ∧ r ≤ ht n

structure Good (r : ℕ) (n : V) : Prop where
  prim : Prim n
  sum : Large.sigma n=0
  nz : support3 n
  lower : r ≤ ht n
  upper : ht n ≤ ceiling r

omit hr in
lemma good_iff {n : V} : n ∈ eligibleN r ↔ Good r n := by
  rw [eligibleN,mem_filter,mem_box]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨b,c,d,e,a⟩,fun g => ⟨g.upper,g.prim,g.sum,g.nz,g.lower⟩⟩

lemma prim_max {x : D.Sources} {n : V} (h : n ∈ candidates D x) : ht n ≤ ceiling r := by
  have a : 8 ≤ r := by have := D.s.large;omega
  exact (mem_box.mp (mem_filter.mp h).1).trans ((Nat.mul_le_mul a
    (Nat.pow_le_pow_left (side_bound D) 2)).trans_eq (by unfold ceiling;ring))

def divisible (r : ℕ) (n : V) := ∃ i, (r:ℤ) ∣ coords n i
def lump (r : ℕ) (n : V) : ℝ := if divisible r n then r else 1

lemma minor_lower {x : D.Sources} {n : V} (e : n ∈ candidates D x)
    (v : ticket D x n ≠ 0) : r ≤ ht n := by
  obtain ⟨_,_,y,g,h,_⟩ := mem_filter.mp e
  by_cases a : varied D x
  · by_cases b : ht n ≤ 60*(r*width r)
    · obtain ⟨k,d,_⟩ := variable_labels D g h a b
      exact height_of_div d y
    exact le_trans (Nat.le_mul_of_pos_right _ D.u.pos) (by omega)
  have z : 60*r^2*width r < ht n := by
    by_contra t
    exact v (by simp [ticket,a,t])
  have w : r ≤ r^2 := Nat.le_self_pow (by decide) _
  have l := Nat.le_mul_of_pos_right (60*r^2) D.u.pos
  omega

lemma good_candidate {x : D.Sources} {n : V} (e : n ∈ candidates D x)
    (v : ticket D x n ≠ 0) (a : Large.sigma n=0) : Good r n :=
  ⟨(mem_filter.mp e).2.1,a,(mem_filter.mp e).2.2.1,minor_lower D e v,prim_max D e⟩

end
end Heal.Split.Closing

/-! ## ZRow -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


open Shell

abbrev Cell (m : ℕ) (j : Site) := Fin (slots j m) × Fin m × Fin m

def digitCol {m : ℕ} {j : Site} (x : Cell m j) : V :=
  ⟨x.1.val,x.2.1.val,x.2.2.val⟩

def digitMatrix {m : ℕ} {j : Site} (w : Row (Cell m j)) : Mat := digitCol ∘ w

def power (m : ℕ) (j : Site) := m ^ dim j

lemma cell_card (m : ℕ) (j : Site) : Fintype.card (Cell m j) = power m j := by
  simp only [Cell,Fintype.card_prod,Fintype.card_fin,power,dim,slots]
  split <;> ring

variable {m : ℕ} {j : Site}

lemma digit_inj : Function.Injective (@digitCol m j) := by
  intro a b h
  simp only [digitCol,Col.mk.injEq,Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))

lemma digit_small (p : 0<m) (x : Cell m j) : ht (digitCol x) ≤ m := by
  have h : slots j m ≤ m := by unfold slots;split;exact p;exact le_rfl
  rw [ht_le]
  simp only [digitCol,Int.natAbs_natCast]
  omega

lemma small_step {n : V} (s : Large.sigma n=0) (h : m ≤ ht n) (p : 0<m)
    {w : Row (Cell m j)} {z : V} (e : stepForm 1 (digitMatrix w) n 1 0 2 z) :
    ht z ≤ 4 := by
  have f (i : Fin 3) : ht (diff (digitMatrix w i) (digitMatrix w 0)) ≤ 2*m :=
    ht_diff (digit_small p _) (digit_small p _)
  have a := f 1
  have b := f 2
  rw [e.1,ht_scale,Nat.cast_one,one_mul] at a
  rw [e.2,ht_scale,Nat.cast_one,neg_mul,one_mul,Int.natAbs_neg] at b
  have l := size3 (i:=1) (j:=0) (k:=2) (by decide) (by decide) (by decide) s
  apply Nat.le_of_mul_le_mul_left _ p
  apply (Nat.mul_le_mul_right _ (h.trans l)).trans
  rw [add_mul]
  omega

lemma init_unique {n : V} {w v : Row (Cell m j)} {z : V} (h : w 0=v 0)
    (a : stepForm 1 (digitMatrix w) n 1 0 2 z) (b : stepForm 1 (digitMatrix v) n 1 0 2 z) :
    w=v := by
  have e : digitMatrix w 0=digitMatrix v 0 := congrArg digitCol h
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · exact h
  · exact digit_inj (repair e (a.1.trans b.1.symm))
  exact digit_inj (repair e (a.2.trans b.2.symm))

def smallRows (m : ℕ) (j : Site) (n : V) :=
  (univ : Finset (Row (Cell m j))).filter fun w => kills n (digitMatrix w)

theorem exact_digits {n : V} (u : Prim n) (s : Large.sigma n=0)
    (h : m ≤ ht n) (p : 0<m) (j : Site) :
    (smallRows m j n).card ≤ power m j * 729 := by
  have a (w : ↥(smallRows m j n)) :
      ∃ z, stepForm 1 (digitMatrix w.val) n 1 0 2 z :=
    equation33 (by decide) (by decide) (by decide) u s (mem_filter.mp w.property).2
      (fun i l => by apply col_ext <;> exact Subsingleton.elim ..)
  choose z e using a
  let f : ↥(smallRows m j n) → Cell m j × ↥(box 4) := fun w =>
    (w.val 0,⟨z w,mem_box.mpr (small_step s h p (e w))⟩)
  have i : Function.Injective f := by
    intro x y d
    have b : z x=z y := congrArg (fun q => q.2.val) d
    exact Subtype.ext (init_unique (congrArg Prod.fst d) (e x) (by rw [b];exact e y))
  have v := Fintype.card_le_of_injective f i
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,cell_card] at v
  exact v.trans (Nat.mul_le_mul_left _ (card_box 4))

end
end Heal.Split.Closing

/-! ## ZPoint -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


variable {r m : ℕ} {j : Site} {n : V}

def signalAt (n : V) (w : Row (Cell m j)) (o : ℕ) :=
  ∑ i, coords n i * component o (digitCol (w i))

def digitPass (n : V) (l : ℕ) (w : Row (Cell m j)) :=
  ∀ o, (l:ℤ) ∣ signalAt n w o

lemma exact_test {w : Row (Cell m j)} (h : ∀ o, signalAt n w o=0) :
    kills n (digitMatrix w) := by
  have a := h 2
  have b := h 0
  have c := h 1
  rw [signalAt,Fin.sum_univ_three] at a b c
  intro i
  rcases cases3 i with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

lemma signal_lim (a : 23040≤r) (p : 0<m) (b : m≤r) (u : Good r n)
    (w : Row (Cell m j)) (o : ℕ) :
    (signalAt n w o).natAbs ≤ r^145 := by
  have e (i : Fin 3) : (component o (digitCol (w i))).natAbs ≤ m := by
    have h := ht_le.mp (digit_small p (w i))
    unfold component
    split_ifs <;> omega
  apply (row_bound e).trans
  exact (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 3≤r) u.upper) b).trans_eq
    (by unfold ceiling;ring)

lemma scale_min (b : m ≤ r) (j : Site) : power m j ^2 ≤ scale r j m := by
  have z : m*m ≤ r*m := Nat.mul_le_mul_right _ b
  unfold power dim scale height
  split
  · exact (le_of_eq (by ring)).trans ((Nat.pow_le_pow_left z 2).trans_eq (by ring))
  exact (le_of_eq (by ring)).trans ((Nat.pow_le_pow_left z 3).trans_eq (by ring))

lemma scale_num (r m : ℕ) (j : Site) : scale r j m = r^dim j * power m j := by
  unfold power dim scale height
  split <;> ring

def fixedOdds (n : V) (m : ℕ) (j : Site) (l : ℕ) :=
  avg (fun w : Row (Cell m j) => yes (digitPass n l w))

lemma point_count (a : 23040 ≤ r) (p : 0<m) (b : m≤r) (u : Good r n)
    (w : Row (Cell m j)) :
    avg (fun l : ↥(menu r m j) => yes (digitPass n l.val w)) * (power m j:ℝ)^2 ≤
    870*Real.log r + yes (kills n (digitMatrix w))*(power m j:ℝ)^2 := by
  haveI : Nonempty ↥(menu r m j) := (menu_populated a p b j).to_subtype
  have v : 0 ≤ Real.log r := zero_le_one.trans (log_ge (by omega))
  by_cases t : kills n (digitMatrix w)
  · rw [yes_of t,one_mul]
    exact (mul_le_of_le_one_left (by positivity) (avg_le_const (fun _ => yes_le _))).trans
      (le_add_of_nonneg_left (by positivity))
  have k : ∃ o, signalAt n w o ≠ 0 := by
    by_contra! h
    exact t (exact_test h)
  obtain ⟨o,e⟩ := k
  have z := equation7 a p b e (signal_lim a p b u w o) j
  have d (l : ↥(menu r m j)) :
      yes (digitPass n l.val w) ≤ yes ((l.val:ℤ) ∣ signalAt n w o) := by
    by_cases y : digitPass n l.val w
    · rw [yes_of y,yes_of (y o)]
    rw [no_of y]
    exact yes_nn _
  rw [no_of t,zero_mul,add_zero]
  apply (mul_le_mul (avg_mono d) (by exact_mod_cast scale_min b j :
    (power m j:ℝ)^2 ≤ scale r j m) (by positivity) (avg_nn fun _ => yes_nn _)).trans
  exact z.trans_eq (by norm_num)

end
end Heal.Split.Closing

/-! ## ZFixed -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


variable {r m : ℕ} {j : Site} {n : V}

lemma cell_populated (p : 0<m) (j : Site) : Nonempty (Cell m j) :=
  Fintype.card_pos_iff.mp (by rw [cell_card];exact pow_pos p _)

lemma power_pos (p : 0<m) (j : Site) : 0 < power m j := pow_pos p _

theorem fixed_local (a : 23040≤r) (p : 0<m) (b : m≤r) (u : Good r n) (j : Site) :
    avg (fun l : ↥(menu r m j) => fixedOdds n m j l.val) ≤
      4096*Real.log r / (power m j:ℝ)^2 := by
  haveI := cell_populated p j
  have y := power_pos p j
  have e := avg_mono (fun w : Row (Cell m j) => point_count a p b u w)
  rw [avg_right,avg_add,avg_const,avg_right,avg_yes,row_card,cell_card] at e
  have c : ((smallRows m j n).card:ℝ)/↑(power m j ^3:ℕ)*(power m j:ℝ)^2 ≤ 729 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (exact_digits u.prim u.sum (b.trans u.lower) p j)) (by positivity :
      0 ≤ (power m j:ℝ)^2)).trans_eq (by push_cast;ring)
  unfold fixedOdds
  rw [avg_swap,le_div_iff₀ (by positivity)]
  apply e.trans
  apply (add_le_add_left c _).trans
  linarith [log_ge (show 30<r by omega)]

lemma coord_const {α : Type} {p : Row α} (a : Equal3 p) (i l : Fin 3) : p i=p l := by
  have b (k : Fin 3) : p 0=p k := by
    rcases cases3 k with rfl|rfl|rfl
    · rfl
    · exact a.1
    exact a.2
  exact (b i).symm.trans (b l)

variable [hr : Fact r.Prime] (D : Scheme r)

lemma fixed_obstruction {x : D.Sources} (g : fits D.s (D.source x) n)
    (z : Large.sigma n=0) (h : Equal3 fun i => coord j (D.inputs x i)) :
    digitPass n (D.s.P j) (D.noise x j) := by
  intro o
  have t : 1 < dim j := by unfold dim;split <;> decide
  by_cases a : o=0
  · subst o
    exact equation29 D g z ⟨j,⟨0,by omega⟩⟩ (coord_const h)
  by_cases k : o=1
  · subst o
    exact equation29 D g z ⟨j,⟨1,t⟩⟩ (coord_const h)
  simp only [signalAt,component,if_neg a,if_neg k,digitCol]
  by_cases f : flat j
  · have b (i) : (D.noise x j i).1.val = 0 := by
      have l : (D.noise x j i).1.val < 1 := (D.noise x j i).1.isLt.trans_le (le_of_eq (if_pos f))
      omega
    simp only [b,Nat.cast_zero,mul_zero,sum_const_zero,dvd_zero]
  exact equation29 D g z ⟨j,⟨2,by rw [dim,if_neg f];decide⟩⟩ (coord_const h)

end
end Heal.Split.Closing

/-! ## ZRecover -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


open Shell

lemma congruent_short {M l : ℕ} {x y : ℤ} (v : 2*M<l)
    (u : x.natAbs ≤ M) (t : y.natAbs ≤ M) (e : (x:ZMod l)=y) : x=y := by
  apply sub_eq_zero.mp
  apply short_multiple ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp e.symm)
  rw [abs_lt];omega

lemma cast_unique {M l : ℕ} {x y : V} (v : 2*M<l)
    (u : ht x ≤ M) (t : ht y ≤ M) (e : cast l x=cast l y) : x=y := by
  rw [ht_le] at u t
  simp only [cast,Col.mk.injEq] at e
  exact col_ext (congruent_short v u.1 t.1 e.1)
    (congruent_short v u.2.1 t.2.1 e.2.1) (congruent_short v u.2.2 t.2.2 e.2.2)

lemma force_last {l : ℕ} [Fact l.Prime] {X Y : Frame (ZMod l)} {n : V}
    {i k t : Fin 3} (a : i≠k) (b : i≠t) (c : k≠t) (q : ¬(l:ℤ) ∣ coords n t)
    (x : mult X (cast l n) = ⟨0,0,0⟩) (y : mult Y (cast l n) = ⟨0,0,0⟩)
    (h : X i=Y i) (g : X k=Y k) : X t=Y t := by
  have e : (coords n t:ZMod l) ≠ 0 := fun z => q ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z)
  have d (v : Col (ZMod l)) : dot v (X t)=dot v (Y t) := by
    have u := perm_rel a b c x v
    rw [h,g] at u
    exact mul_right_cancel₀ e (add_left_cancel (u.trans (perm_rel a b c y v).symm))
  apply col_ext
  · simpa [dot] using d ⟨1,0,0⟩
  · simpa [dot] using d ⟨0,1,0⟩
  simpa [dot] using d ⟨0,0,1⟩

variable {r : ℕ} [hr : Fact r.Prime]
variable (s : Params r) (t : Code r) (j : Site) (p : Row (Point (ZMod r)))

def loc (n : V) (v : Random.Seed s j) :=
  mult (modFrame (s.P j) (draw s t j p v)) (cast (s.P j) n) = ⟨0,0,0⟩

def residue (v : Random.Seed s j) (i : Fin 3) :=
  (mix j v.1).act (node s t j (coord j (p i)))

lemma same_raw {v w : Random.Seed s j} {i : Fin 3} (u : residue s t j p v i=residue s t j p w i)
    (e : v.2 i=w.2 i) : draw s t j p v i=draw s t j p w i := by
  change s.localF (vary t (fun _ => v.1)) j (coord j (p i)) =
    s.localF (vary t (fun _ => w.1)) j (coord j (p i)) at u
  simp only [draw,Params.raw,u,e]

theorem recover_loc {S : Finset (ZMod r)} (u : Alphabet S) (d : ∀ o, Grid S (p o))
    {n : V} {i l k : Fin 3} (a : i≠l) (b : i≠k) (c : l≠k)
    (e : coord j (p i) = coord j (p l)) (f : coord j (p i) ≠ coord j (p k))
    (q : ¬(s.P j:ℤ) ∣ coords n k) {v w : Random.Seed s j}
    (x : loc s t j p n v) (y : loc s t j p n w)
    (g : v.2 i=w.2 i) (h : v.2 l=w.2 l)
    (m : residue s t j p v i=residue s t j p w i) (r' : dummy s j v=dummy s j w) : v=w := by
  letI : Fact (s.P j).Prime := ⟨s.prime j⟩
  have t1 := same_raw s t j p m g
  have t2 := same_raw s t j p (by unfold residue at m ⊢;rwa [e] at m) h
  have t3 : draw s t j p v k=draw s t j p w k := by
    have z : 2*(r*s.m j) < s.P j := by
      have y' := s.minor_bound j
      have z' : 2*(r*s.m j)^2 < s.P j := by exact_mod_cast y'
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : (2:ℕ)≠0) _)) z'
    apply cast_unique z (draw_size ..) (draw_size ..)
    exact force_last a b c q x y (congrArg (cast (s.P j)) t1) (congrArg (cast (s.P j)) t2)
  apply different_seed s t j p u d f _ r'
  funext o
  have l' : o=i ∨ o=l ∨ o=k := by omega
  rcases l' with rfl|rfl|rfl
  · exact t1
  · exact t2
  exact t3

end
end Heal.Split.Closing

/-! ## ZDraw -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


open Shell

variable {r : ℕ} [hr : Fact r.Prime]
variable (s : Params r) (t : Code r) (j : Site) (p : Row (Point (ZMod r)))

lemma flat_residue (h : flat j) (v : Random.Seed s j) (i : Fin 3) :
    (residue s t j p v i).a = 1 := by
  rw [residue,flat_first _ h]
  exact Params.A_fixed j h _

theorem changed_count {S : Finset (ZMod r)} (u : Alphabet S) (d : ∀ o, Grid S (p o))
    {n : V} {i l k : Fin 3} (a : i≠l) (b : i≠k) (c : l≠k)
    (e : coord j (p i) = coord j (p l)) (f : coord j (p i) ≠ coord j (p k))
    (q : ¬(s.P j:ℤ) ∣ coords n k) :
    (univ.filter (loc s t j p n)).card * scale r j (s.m j) ≤
      r^6 * s.size j^3 := by
  let H := univ.filter (loc s t j p n)
  have card : s.size j = power (s.m j) j := (s.card_digit j).symm.trans (cell_card _ _)
  rw [scale_num,← card]
  by_cases z : flat j
  · let α := s.Digit j × s.Digit j × Knob (ZMod r) × ZMod r × ZMod r
    let F (v : Random.Seed s j) : α :=
      (v.2 i,v.2 l,dummy s j v,(residue s t j p v i).u,(residue s t j p v i).v)
    have g : H.card ≤ (univ : Finset α).card := by
      apply card_le_card_of_injOn F (fun _ _ => mem_univ _)
      intro v x w y h
      simp only [F,α,Prod.mk.injEq] at h
      exact recover_loc s t j p u d a b c e f q (mem_filter.mp x).2 (mem_filter.mp y).2
        h.1 h.2.1 (col_ext ((flat_residue s t j p z v i).trans
          (flat_residue s t j p z w i).symm) h.2.2.2.1 h.2.2.2.2) h.2.2.1
    simp only [α,card_univ,Fintype.card_prod,Knob,Fintype.card_units,ZMod.card,s.card_digit] at g
    have g' := g.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le r 1)))))
    rw [dim,if_pos z]
    exact (Nat.mul_le_mul_right _ g').trans_eq (by ring)
  let α := s.Digit j × s.Digit j × Col (ZMod r)
  let F (v : Random.Seed s j) : α := (v.2 i,v.2 l,residue s t j p v i)
  have g : H.card ≤ (univ : Finset α).card := by
    apply card_le_card_of_injOn F (fun _ _ => mem_univ _)
    intro v x w y h
    simp only [F,α,Prod.mk.injEq] at h
    exact recover_loc s t j p u d a b c e f q (mem_filter.mp x).2 (mem_filter.mp y).2
      h.1 h.2.1 h.2.2 (by simp [dummy,z])
  simp only [α,card_univ,Fintype.card_prod,s.card_digit,col_size] at g
  rw [dim,if_neg z]
  exact (Nat.mul_le_mul_right _ g).trans_eq (by ring)

end
end Heal.Split.Closing

/-! ## ZLoose -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


open Shell

def changeOdds (n : V) (r m : ℕ) (j : Site) (l : ℕ) : ℝ :=
  4 / (scale r j m:ℝ) + ∑ i, yes ((l:ℤ) ∣ coords n i)

lemma scale_positive {r m : ℕ} (a : 0<r) (b : 0<m) (j : Site) : 0<scale r j m := by
  rw [scale_num,power]
  positivity

lemma change_local {r m : ℕ} {n : V} (a : 23040≤r) (p : 0<m) (b : m≤r) (u : Good r n)
    (j : Site) :
    avg (fun l : ↥(menu r m j) => changeOdds n r m j l.val) ≤
      4096*Real.log r / (scale r j m:ℝ) := by
  haveI : Nonempty ↥(menu r m j) := (menu_populated a p b j).to_subtype
  have h := scale_positive (by omega : 0<r) p j
  have t (i : Fin 3) : avg (fun l : ↥(menu r m j) => yes ((l.val:ℤ) ∣ coords n i)) *
      (scale r j m:ℝ) ≤ 6*(143:ℝ)*Real.log r := by
    have d := coord_abs u.nz i
    simpa only [Nat.cast_ofNat] using equation7 a p b (Int.natAbs_pos.mp d.1)
      (show (coords n i).natAbs ≤ r^143 from d.2.trans u.upper) j
  have e := sum_le_sum (s:=univ) fun i _ => t i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul] at e
  unfold changeOdds
  rw [avg_add,avg_const,avg_sum,le_div_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  norm_num only [Nat.cast_ofNat] at e
  linarith [log_ge (show 30<r by omega)]

lemma change_bound (r : ℕ) [hr : Fact r.Prime] (s : Params r) (t : Code r) (j : Site)
    {p : Row (Point (ZMod r))} {S : Finset (ZMod r)} (a : Alphabet S)
    (b : ∀ o, Grid S (p o)) (g : ok p) (h : ¬ Equal3 fun i => coord j (p i)) (n : V) :
    avg (fun v => yes (loc s t j p n v)) ≤ changeOdds n r (s.m j) j (s.P j) := by
  obtain ⟨i,l,k,e,f,y,u,d⟩ := pattern3 (coord_repeat g j) h
  haveI : Nonempty (Random.Seed s j) := Fintype.card_pos_iff.mp (seed_pos s j)
  unfold changeOdds
  have m := scale_positive hr.out.pos (s.pos j) j
  by_cases z : (s.P j:ℤ) ∣ coords n k
  · apply (avg_le_const (fun _ => yes_le _)).trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← yes_of z]
    exact single_le_sum (f:=fun i => yes ((s.P j:ℤ) ∣ coords n i)) (fun _ _ => yes_nn _) (mem_univ k)
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => yes_nn _)
  rw [avg_yes,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (changed_count s t j p a b e f y u d z).trans (seed_size s j)

end
end Heal.Split.Closing

/-! ## ZKernel -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def same (p : Row (Point (ZMod r))) (j : Site) := Equal3 (fun i => coord j (p i))
def gate (n : V) (p : Row (Point (ZMod r))) (j : Site) (v : Random.Seed D.s j) :=
  if same p j then yes (digitPass n (D.s.P j) v.2)
  else yes (loc D.s D.t j p n v)

lemma gate_nn (n : V) (p : Row (Point (ZMod r))) (j : Site) (v : Random.Seed D.s j) :
    0 ≤ gate D n p j v := by unfold gate;split <;> exact yes_nn _

lemma gate_ok {n : V} (u : Large.sigma n=0) {f : Blocks r} {x : D.Sources}
    (g : fits D.s ((turn D f).source x) n) (j : Site) :
    gate D n (D.inputs x) j (f j,D.noise x j)=1 := by
  unfold gate
  split
  · rename_i h
    exact yes_of (fixed_obstruction (turn D f) g u (j:=j) h)
  exact yes_of (values_mod (turn D f) g j)

def odds (n : V) (p : Row (Point (ZMod r))) (j : Site) (l : ℕ) :=
  if same p j then fixedOdds n (width r) j l
  else changeOdds n r (width r) j l

omit hr in
lemma odds_nn (n : V) (p : Row (Point (ZMod r))) (j : Site) (l : ℕ) :
    0 ≤ odds n p j l := by
  unfold odds
  split
  · exact avg_nn fun _ => yes_nn _
  exact add_nonneg (by positivity) (sum_nonneg fun _ _ => yes_nn _)

lemma conditional (z : Supply r) {p : Row (Point (ZMod r))}
    (a : ∀ o, Grid D.S (p o)) (b : ok p) (n : V) (j : Site) :
    avg (gate (assemble D z) n p j) ≤ odds n p j (z j).val := by
  by_cases e : same p j
  · rw [avg_prod,odds,if_pos e]
    apply avg_le_const
    intro f
    simp only [gate,if_pos e]
    exact le_rfl
  unfold gate odds
  simp only [if_neg e]
  exact change_bound r _ _ j D.a a b e n

def localCost (p : Row (Point (ZMod r))) (j : Site) :=
  4096*Real.log r /
    (if same p j then (power (width r) j:ℝ)^2 else (scale r j (width r):ℝ))

include D in
lemma local_average {n : V} (u : Good r n) (p : Row (Point (ZMod r))) (j : Site) :
    avg (fun l : ↥(menu r (width r) j) => odds n p j l.val) ≤ localCost p j := by
  unfold odds localCost
  by_cases e : same p j
  · simp only [if_pos e]
    exact fixed_local (start_ok D) D.u.pos D.u.le u j
  simp only [if_neg e]
  exact change_local (start_ok D) D.u.pos D.u.le u j

def panel (n : V) (p : Row (Point (ZMod r))) :=
  avg (fun f : Blocks r => avg (fun w : D.s.Noise => ∏ j, gate D n p j (f j,w j)))

theorem panel_estimate {n : V} (u : Good r n) {p : Row (Point (ZMod r))}
    (a : ∀ o, Grid D.S (p o)) (b : ok p) :
    avg (fun z => panel (assemble D z) n p) ≤ ∏ j, localCost p j := by
  let F (j : Site) (l : ↥(menu r (width r) j)) := odds n p j l.val
  have k (z : Supply r) : panel (assemble D z) n p ≤ ∏ j, F j (z j) := by
    unfold panel
    rw [paired (α:=fun _ => Block (ZMod r)) (β:=fun j => Row ((assemble D z).s.Digit j))
      (gate (assemble D z) n p)]
    exact prod_le_prod (fun _ _ => avg_nn (fun _ => gate_nn ..))
      (fun j _ => conditional D z a b n j)
  apply (avg_mono k).trans
  rw [avg_pi F]
  exact prod_le_prod (fun _ _ => avg_nn (fun _ => odds_nn ..))
    (fun j _ => local_average D u p j)

end
end Heal.Split.Closing

/-! ## ZFactor -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime]

def discount (m : ℕ) (x : Row (ZMod r)) : ℝ := if Equal3 x then 1 else (m:ℝ)/r

def tip (m : ℕ) (x y : Row (ZMod r)) : ℝ :=
  if Equal3 x then (if Equal3 y then (m:ℝ)/r else 1/(r:ℝ))
  else if Equal3 y then 1/(r:ℝ) else (m:ℝ)/(r:ℝ)^2

def ticketLimit (p : Row (Point (ZMod r))) (n : V) :=
  400000 * lump r n * tip (width r) (xs p) (ys p)

def weights (p : Row (Point (ZMod r))) :=
  discount (width r) (xs p)^7 * discount (width r) (ys p)^10

omit hr in
lemma tip_nn (m : ℕ) (x y : Row (ZMod r)) : 0 ≤ tip m x y := by
  unfold tip
  split_ifs <;> positivity

omit hr in
lemma weights_nn (p : Row (Point (ZMod r))) : 0 ≤ weights p := by
  unfold weights discount
  split_ifs <;> positivity

lemma lump_ge (n : V) : 1 ≤ lump r n := by
  unfold lump
  split
  · exact_mod_cast hr.out.pos
  exact le_rfl

lemma ticketLimit_nn (p : Row (Point (ZMod r))) (n : V) :
    0 ≤ ticketLimit p n :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (lump_ge _))) (tip_nn ..)

lemma cost_site (h : 0<width r) (p : Row (Point (ZMod r))) (j : Site) :
    localCost p j * (width r:ℝ)^(2*dim j) =
    (4096*Real.log r)*discount (width r) (fun i => coord j (p i)) ^ dim j := by
  have t : 0<(r:ℝ) := by exact_mod_cast hr.out.pos
  rw [localCost,scale_num,power]
  simp only [Nat.cast_mul,Nat.cast_pow,same,discount]
  split
  · rw [one_pow,mul_one,mul_comm 2,pow_mul,div_mul_cancel₀ _ (by positivity)]
  rw [mul_comm 2,pow_mul,div_pow]
  field_simp
  ring

lemma seven (f : Site → ℝ) :
    (∏ j, f j) = f 0*(f 1*(f 2*(f 3*(f 4*(f 5*f 6))))) := by
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,prod_empty,mul_one]
  rfl

lemma combined_cost (h : 0<width r) (p : Row (Point (ZMod r))) :
    (∏ j, localCost p j) * (width r:ℝ)^34 =
      (4096*Real.log r)^7 * weights p := by
  have a := prod_congr (s₁:=univ) rfl (fun j _ => cost_site h p j)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ] at a
  have b : (∏ j, (width r:ℝ)^(2*dim j))=(width r:ℝ)^34 := by
    rw [seven]
    let m := (width r:ℝ)
    change m^4*(m^4*(m^6*(m^4*(m^4*(m^6*m^6)))))=m^34
    ring
  have c : (∏ j, discount (width r) (fun i => coord j (p i)) ^ dim j) = weights p := by
    rw [seven]
    let x := discount (width r) (xs p)
    let y := discount (width r) (ys p)
    change x^2*(x^2*(x^3*(y^2*(y^2*(y^3*y^3)))))=x^7*y^10
    ring
  rw [b,c] at a
  exact a

end
end Heal.Split.Closing

/-! ## ZWidth -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


def absorbC : ℝ := 2*154^10

set_option maxRecDepth 5500 in
set_option maxHeartbeats 750000 in
lemma width_saving {r m : ℝ} (h : 1≤r) (_p : 0≤m)
    (a : m^17 ≤ 2^17*(r^16*Real.log r)) :
    (m/r) * Real.log r^9 ≤ absorbC := by
  have u := Real.log_nonneg h
  have t : 0<r := zero_lt_one.trans_le h
  have v : Real.log r^154 ≤ 154^154*r := by
    simpa only [Nat.cast_ofNat] using log_pow h (by decide : 0<154)
  rw [div_mul_eq_mul_div,div_le_iff₀ t]
  apply le_of_pow_le_pow_left₀ (by decide : (17:ℕ)≠0) (by unfold absorbC;positivity)
  calc
    _ = m^17 * Real.log r^153 := by ring
    _ ≤ (2^17*(r^16*Real.log r))*Real.log r^153 :=
      mul_le_mul_of_nonneg_right a (by positivity)
    _ = 2^17*r^16*Real.log r^154 := by ring
    _ ≤ 2^17*r^16*(154^154*r) := mul_le_mul_of_nonneg_left v (by positivity)
    _ ≤ 2^17*r^16*(154^170*r) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) t.le)
      (by positivity)
    _ = _ := by unfold absorbC;ring

lemma full_change {r m : ℝ} (t : 0<r) (p : 0<m)
    (a : m^17 ≤ 2^17*(r^16*Real.log r)) :
    r^2*(m/r^2)*((m/r)^7*(m/r)^10) ≤ 2^17*Real.log r*(m/r) := by
  rw [← pow_add]
  change _ * (m/r)^17 ≤ _
  calc
    _ = m^17 * (m/r^17) := by field_simp;ring
    _ ≤ (2^17*(r^16*Real.log r)) * (m/r^17) := mul_le_mul_of_nonneg_right a (by positivity)
    _ = _ := by field_simp;ring

variable {r : ℕ}

lemma cost_algebra (a : 30<r) (p : 0<width r) (x y : Row (ZMod r)) :
    (r:ℝ)^2 * tip (width r) x y *
      (discount (width r) x ^7 * discount (width r) y ^10) ≤
      (2^17*Real.log r*((width r:ℝ)/r)) * ((premium r x:ℝ)*premium r y) := by
  have f := log_ge a
  have t : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have w := (width_bounds a).2
  let d := (width r:ℝ)/r
  have z : d ≤ 1 := (div_le_iff₀ t).mpr (by rw [one_mul];exact_mod_cast w.1)
  have u : 0≤d := by unfold d;positivity
  have h (k : ℕ) (l : 1≤k) : d^k ≤ 2^17*Real.log r*d := by
    have v : d^k ≤ d := (pow_le_pow_of_le_one u z l).trans_eq (pow_one _)
    exact v.trans (le_mul_of_one_le_left u (by linarith))
  unfold tip discount premium
  by_cases e : Equal3 x <;> by_cases g : Equal3 y <;>
    simp only [e,g,if_true,if_false,one_pow,one_mul,mul_one,Nat.cast_one]
  · have v := mul_le_mul_of_nonneg_right (h 1 le_rfl) (sq_nonneg (r:ℝ))
    rw [pow_one] at v
    exact (le_of_eq (mul_comm ..)).trans (v.trans_eq (by ring))
  · exact (le_of_eq (by unfold d;field_simp;ring)).trans (mul_le_mul_of_nonneg_right
      (h 10 (by decide)) t.le)
  · exact (le_of_eq (by unfold d;field_simp;ring)).trans (mul_le_mul_of_nonneg_right
      (h 7 (by decide)) t.le)
  exact full_change t (by positivity) w.2.2

end
end Heal.Split.Closing

/-! ## ZTicket -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma div_x {x : D.Sources} {n : V} (h : n ∈ candidates D x)
    (a : ¬ Equal3 (xs (D.inputs x))) : divisible r n := by
  obtain ⟨_,_,_,t,v,_⟩ := mem_filter.mp h
  obtain ⟨i,j,k,b,c,e,l,g⟩ := pattern3 v.2.1 a
  exact ⟨k,(singleton_x D t b c e l g).1⟩

lemma varied_iff (x : D.Sources) : varied D x ↔
    ¬(Equal3 (xs (D.inputs x)) ∧ Equal3 (ys (D.inputs x))) := by
  constructor
  · rintro ⟨i,j,h⟩ ⟨a,b⟩
    exact h (Prod.ext (coord_const a i j) (coord_const b i j))
  intro h
  by_contra! d
  have u : ∀ i j, D.inputs x i=D.inputs x j := by
    intro i j
    by_contra l
    exact d ⟨i,j,l⟩
  exact h ⟨⟨congrArg Prod.fst (u 0 1),congrArg Prod.fst (u 0 2)⟩,
    ⟨congrArg Prod.snd (u 0 1),congrArg Prod.snd (u 0 2)⟩⟩

lemma budget_small {x : D.Sources} {n : V} (h : n ∈ candidates D x)
    (v : varied D x) (s : ht n ≤ 60*(r*width r)) :
    lump r n=r ∧ ticket D x n = 401*width r := by
  obtain ⟨_,_,_,t,y,_⟩ := mem_filter.mp h
  obtain ⟨k,b,_⟩ := variable_labels D t y v s
  have e : ht n ≤ 180*(r*width r)^2 := by
    have z : r*width r ≤ (r*width r)^2 := Nat.le_self_pow (by decide) _
    omega
  rw [lump,if_pos (show divisible r n from ⟨k,b⟩),ticket,if_pos v,if_pos e]
  exact ⟨rfl,rfl⟩

lemma budget_big {x : D.Sources} {n : V} (v : varied D x)
    (s : 60*(r*width r) < ht n) : ticket D x n * (r:ℝ) ≤ 400000*ht n := by
  rw [ticket,if_pos v]
  split
  · have a : 401*width r*r ≤ 400000*ht n := by rw [mul_assoc,mul_comm (width r)];omega
    exact_mod_cast a
  rename_i t
  have y : width r^2*r ≤ (r*width r)^2 := by
    rw [mul_pow,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have a : colors (width r)*r ≤ 400000*ht n := by
    rw [colors,mul_assoc]
    omega
  exact_mod_cast a

lemma mixed {x : D.Sources} {n : V} (h : n ∈ candidates D x)
    (v : varied D x) (a : r≤ht n) :
    ticket D x n ≤ 400000*lump r n*(1/(r:ℝ))*ht n := by
  have t : 0<(r:ℝ) := by exact_mod_cast hr.out.pos
  by_cases s : ht n ≤ 60*(r*width r)
  · obtain ⟨u,y⟩ := budget_small D h v s
    rw [u,y,mul_assoc (400000:ℝ) (r:ℝ),mul_one_div_cancel t.ne',mul_one]
    exact_mod_cast (show 401 * width r ≤ 400000*ht n by have := D.u.le;omega)
  have g := budget_big D v (lt_of_not_ge s)
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,le_div_iff₀ t]
  exact g.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num) (lump_ge n)) (by positivity))

lemma both_move {x : D.Sources} {n : V} (h : n ∈ candidates D x)
    (v : varied D x) (a : r≤ht n) (u : ¬Equal3 (xs (D.inputs x))) :
    ticket D x n ≤ 400000*lump r n*((width r:ℝ)/(r:ℝ)^2)*ht n := by
  have t : 0<(r:ℝ) := by exact_mod_cast hr.out.pos
  rw [lump,if_pos (div_x D h u),show 400000*(r:ℝ)*((width r:ℝ)/(r:ℝ)^2)=
      400000*width r/(r:ℝ) by field_simp;ring,div_mul_eq_mul_div,le_div_iff₀ t]
  by_cases s : ht n ≤ 60*(r*width r)
  · rw [(budget_small D h v s).2]
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_right _ (show 401 ≤ 400000 by decide)) a
  exact (budget_big D v (lt_of_not_ge s)).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num) (by exact_mod_cast D.u.pos)) (by positivity))

end
end Heal.Split.Closing

/-! ## ZTotal -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma constant_ticket {x : D.Sources} {n : V} (v : ¬ varied D x) :
    ticket D x n ≤ 400000*lump r n*((width r:ℝ)/r)*ht n := by
  have t : 0<(r:ℝ) := by exact_mod_cast hr.out.pos
  have l := lump_ge (r:=r) n
  have d : 0≤lump r n := zero_le_one.trans l
  rw [ticket,if_neg v]
  split
  · rename_i h
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) l) (by positivity :
        (0:ℝ) ≤ (width r:ℝ)/r)) (by positivity : (0:ℝ) ≤ ht n))
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ t]
    have y : width r^2*r ≤ ht n := by
      have h1 : width r^2*r ≤ r^2*width r := by
        exact (le_of_eq (by ring)).trans
          ((Nat.mul_le_mul_left (r*width r) D.u.le).trans_eq (by ring))
      rw [mul_assoc] at h
      omega
    have w : 401*width r*colors (width r)*r ≤ 400000*width r*ht n := by
      rw [colors]
      apply le_trans _ (Nat.mul_le_mul_left (400000*width r) y)
      calc
        _ = 320800*(width r*(width r^2*r)) := by ring
        _ ≤ 400000*(width r*(width r^2*r)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    exact_mod_cast w
  positivity

lemma ticket_bound {x : D.Sources} {n : V} (h : n ∈ candidates D x) (a : r≤ht n) :
    ticket D x n ≤ ticketLimit (D.inputs x) n * ht n := by
  rw [ticketLimit,tip]
  by_cases u : Equal3 (xs (D.inputs x))
  · by_cases t : Equal3 (ys (D.inputs x))
    · rw [if_pos u,if_pos t]
      exact constant_ticket D (fun v => (varied_iff D x).mp v ⟨u,t⟩)
    rw [if_pos u,if_neg t]
    exact mixed D h ((varied_iff D x).mpr (fun y => t y.2)) a
  have v := (varied_iff D x).mpr (fun y => u y.1)
  rw [if_neg u]
  split
  · exact mixed D h v a
  exact both_move D h v a u

def burden (r : ℕ) (n : V) := lump r n / (ht n:ℝ)^2
def ratio (r : ℕ) (n : V) := (modulus r:ℝ)^2 / ((r:ℝ)^34*(ht n:ℝ)^2)
def allowance (p : Row (Point (ZMod r))) (n : V) : ℝ :=
  ratio r n * ticketLimit p n

lemma allowance_nn (p : Row (Point (ZMod r))) (n : V) : 0≤allowance p n :=
  mul_nonneg (by unfold ratio;positivity) (ticketLimit_nn ..)

lemma limit_h : D.s.h ≤ modulus r := D.u.modulus.2

lemma pay {x : D.Sources} {n : V} (h : n ∈ candidates D x) (a : r≤ht n) :
    factorH D.s n * (ticket D x n / D.q) ≤ allowance (D.inputs x) n := by
  have t : 0<(r:ℝ) := by exact_mod_cast hr.out.pos
  have l : 0<(ht n:ℝ) := by exact_mod_cast hr.out.pos.trans_le a
  have y : (r:ℝ)^34 ≤ D.q := by exact_mod_cast D.lower.le
  have z : (D.s.h:ℝ) ≤ modulus r := by exact_mod_cast limit_h D
  have b := ticket_nn D x n
  unfold factorH
  apply le_trans (mul_le_mul
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) z 2)
      (by positivity : 0≤(ht n:ℝ)^3))
    ((div_le_div_of_nonneg_left b (by positivity) y).trans
      (div_le_div_of_nonneg_right (ticket_bound D h a) (by positivity)))
    (by positivity) (by positivity))
  unfold allowance ratio
  exact le_of_eq (by field_simp;ring)

end
end Heal.Split.Closing

/-! ## ZPrice -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


def factorC : ℝ := 23040^14*400000*4096^7
def unitC : ℝ := factorC*2^17*absorbC

variable {r : ℕ} [hr : Fact r.Prime]

lemma ratio_eq (n : V) : ratio r n =
    23040^14 * (r:ℝ)^2 * (width r:ℝ)^34 / (ht n:ℝ)^2 := by
  have t : 0<(r:ℝ) := by exact_mod_cast hr.out.pos
  unfold ratio modulus
  push_cast
  rw [← div_div]
  congr 1
  field_simp
  ring

lemma price_eq (n : V) (p : Row (Point (ZMod r))) (t : 0<width r) :
    allowance p n * (∏ j, localCost p j) * Real.log r =
      factorC * burden r n * (Real.log r)^8 *
       ((r:ℝ)^2 * tip (width r) (xs p) (ys p) * weights p) := by
  rw [allowance,ratio_eq,ticketLimit]
  calc
    _ = 23040^14 * 400000 * burden r n * (r:ℝ)^2 * tip (width r) (xs p) (ys p) *
      ((∏ j, localCost p j) * (width r:ℝ)^34) * Real.log r := by unfold burden;ring
    _ = _ := by rw [combined_cost t]; unfold factorC;ring

lemma burden_nn (n : V) : 0≤burden r n := by
  have a := zero_le_one.trans (lump_ge (r:=r) n)
  unfold burden
  positivity

lemma price_total (n : V) (p : Row (Point (ZMod r))) (t : 0<width r)
    (a : 30<r) (y : ok p) :
    allowance p n * (∏ j, localCost p j) * Real.log r ≤
      unitC * burden r n * ((expense (xs p):ℝ)*expense (ys p)) := by
  have f : 0≤factorC := by unfold factorC;positivity
  have b := burden_nn (r:=r) n
  have h := width_saving (by exact_mod_cast hr.out.pos : (1:ℝ) ≤ r)
    (Nat.cast_nonneg (width r)) (width_bounds a).2.2.2
  rw [price_eq n p t,expense,expense,if_pos y.1,if_pos y.2]
  apply (mul_le_mul_of_nonneg_left (cost_algebra a t (xs p) (ys p))
    (by positivity : 0 ≤ factorC * burden r n * Real.log r^8)).trans
  apply le_trans _ (le_of_eq (show
    factorC * 2^17 * burden r n * ((premium r (xs p):ℝ)*premium r (ys p))*absorbC = _
    by unfold unitC;ring))
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  exact le_of_eq (by ring)

end
end Heal.Split.Closing

/-! ## ZBands -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


open Shell

def otherAxis (i : Fin 3) : Fin 3 := if i=0 then 1 else 0

lemma two_entries {n m : V} (u : Large.sigma n=0) (v : Large.sigma m=0) (i : Fin 3)
    (a : coords n i=coords m i) (b : coords n (otherAxis i)=coords m (otherAxis i)) : n=m := by
  unfold Large.sigma at u v
  rcases cases3 i with rfl|rfl|rfl
  · change n.a=m.a at a
    change n.u=m.u at b
    exact col_ext a b (by omega)
  · change n.u=m.u at a
    change n.a=m.a at b
    exact col_ext b a (by omega)
  change n.v=m.v at a
  change n.a=m.a at b
  exact col_ext b (by omega) a

lemma component_count {r R h : ℕ} {T : Finset V} (i : Fin 3)
    (t : ∀ n ∈ T, Good r n) (y : ∀ n ∈ T, ht n ≤ R)
    (w : ∀ n ∈ T, (h:ℤ) ∣ coords n i) :
    T.card*h ≤ 4*R^2 := by
  let I (k : ℕ) := range (R/k) ×ˢ (univ : Finset Bool)
  let F (n : V) := (indexS h (coords n i),indexS 1 (coords n (otherAxis i)))
  have z : T.card ≤ (I h ×ˢ I 1).card := by
    apply card_le_card_of_injOn F
    · intro n e
      have a := coord_abs (t n e).nz i
      have b := coord_abs (t n e).nz (otherAxis i)
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr
        (index_lt a.1 (a.2.trans (y n e)) (w n e)),mem_univ _⟩,
        mem_product.mpr ⟨mem_range.mpr (index_lt b.1 (b.2.trans (y n e))
          (by simp : ((1:ℕ):ℤ) ∣ coords n (otherAxis i))),mem_univ _⟩⟩
    intro n a m b e
    have f := t n a
    have g := t m b
    apply two_entries f.sum g.sum i
    · exact index_inj (coord_abs f.nz i).1 (coord_abs g.nz i).1
        (w n a) (w m b) (congrArg Prod.fst e)
    exact index_inj (h:=1) (coord_abs f.nz (otherAxis i)).1 (coord_abs g.nz (otherAxis i)).1
      (by simp) (by simp) (congrArg Prod.snd e)
  simp only [I,card_product,card_univ,card_range,Fintype.card_bool,Nat.div_one] at z
  exact (Nat.mul_le_mul_right _ z).trans ((le_of_eq (by ring)).trans
    ((Nat.mul_le_mul_left (4*R) (Nat.div_mul_le_self R h)).trans_eq (by ring)))

lemma lump_sum {r R : ℕ} {T : Finset V} (t : T ⊆ eligibleN r) (y : ∀ n ∈ T, ht n ≤ R) :
    ∑ n ∈ T, lump r n ≤ 16*(R:ℝ)^2 := by
  let U (i : Fin 3) := T.filter fun n => (r:ℤ) ∣ coords n i
  have e (i : Fin 3) : (U i).card*r ≤ 4*R^2 :=
    component_count i (fun _ h => good_iff.mp (t (mem_filter.mp h).1))
      (fun _ h => y _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have a : (T.card:ℝ) ≤ 4*(R:ℝ)^2 := by
    have b := component_count (h:=1) 0 (fun _ h => good_iff.mp (t h)) y (by simp)
    rw [mul_one] at b
    exact_mod_cast b
  have g (i : Fin 3) : ∑ n ∈ T, yes ((r:ℤ) ∣ coords n i)*r ≤ 4*(R:ℝ)^2 := by
    rw [← sum_mul,sum_yes]
    exact_mod_cast e i
  have d (n : V) : lump r n ≤ 1+∑ i, yes ((r:ℤ) ∣ coords n i)*r := by
    rw [lump]
    split
    · rename_i v
      obtain ⟨i,w⟩ := v
      apply le_add_of_nonneg_of_le zero_le_one
      apply le_trans _ (single_le_sum
        (f:=fun i => yes ((r:ℤ) ∣ coords n i)*r)
        (fun _ _ => mul_nonneg (yes_nn _) (Nat.cast_nonneg _)) (mem_univ i))
      simp only [yes_of w,one_mul,le_refl]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (yes_nn _) (by positivity))
  apply (sum_le_sum (s:=T) fun n _ => d n).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_comm,Fin.sum_univ_three]
  linarith [g 0,g 1,g 2]

end
end Heal.Split.Closing

/-! ## ZBurden -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime]

lemma burden_band {R : ℕ} (p : 0<R) {T : Finset V} (t : T ⊆ eligibleN r)
    (y : ∀ n ∈ T, ht n ≤ R) (h : ∀ n ∈ T, R/2 < ht n) :
    ∑ n ∈ T, burden r n ≤ 64 := by
  have a (n : V) (e : n ∈ T) :
      burden r n ≤ lump r n / ((R:ℝ)/2)^2 := by
    apply div_le_div_of_nonneg_left (zero_le_one.trans (lump_ge n)) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have v := h n e
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show R ≤ ht n*2 by omega)
  apply (sum_le_sum a).trans
  rw [← Sample.sum_div,div_le_iff₀ (by positivity)]
  exact (lump_sum t y).trans_eq (by ring)

theorem burden_total (u : 30<r) :
    ∑ n ∈ eligibleN r, burden r n ≤ 18432*Real.log r := by
  apply (dyadic (T:=eligibleN r) (by norm_num : (0:ℝ)≤64)
    (fun _ h => hr.out.pos.trans_le (good_iff.mp h).lower)
    (fun _ p _ => burden_band p) (ceiling r) (fun _ h => (good_iff.mp h).upper)).trans
  rw [ceiling,Nat.cast_pow,Real.log_pow]
  norm_num
  linarith [log_ge u]

def aggregateC := 18432*unitC

lemma unit_nn : 0≤unitC := by unfold unitC factorC absorbC;positivity

variable (D : Scheme r)

def estimate (p : Row (Point (ZMod r))) (n : V) :=
  if ok p then allowance p n * panel D n p else 0

def normalMean (p : Row (Point (ZMod r))) :=
  ∑ n ∈ eligibleN r, estimate D p n

theorem per_normal {n : V} (u : Good r n) {p : Row (Point (ZMod r))}
    (a : ∀ o, Grid D.S (p o)) :
    avg (fun z => estimate (assemble D z) p n) * Real.log r ≤
      unitC * burden r n * ((expense (xs p):ℝ)*expense (ys p)) := by
  have l := zero_le_one.trans (log_ge D.s.large)
  by_cases y : ok p
  · simp only [estimate,if_pos y]
    rw [avg_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (panel_estimate D u a y) (allowance_nn p n)) l).trans
        (price_total n p D.u.pos D.s.large y)
  simp only [estimate,if_neg y,avg,sum_const_zero,zero_div,zero_mul]
  exact mul_nonneg (mul_nonneg unit_nn (burden_nn _)) (by positivity)

theorem per_label {p : Row (Point (ZMod r))} (a : ∀ o, Grid D.S (p o)) :
    avg (fun z => normalMean (assemble D z) p) ≤
      aggregateC * ((expense (xs p):ℝ)*expense (ys p)) := by
  have l : 0<Real.log r := zero_lt_one.trans_le (log_ge D.s.large)
  unfold normalMean
  rw [avg_sum]
  apply le_of_mul_le_mul_right _ l
  rw [sum_mul]
  apply (sum_le_sum fun _ h => per_normal D (good_iff.mp h) a).trans
  rw [← sum_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (burden_total D.s.large) unit_nn) (by positivity)).trans_eq (by unfold aggregateC;ring)

end
end Heal.Split.Closing

/-! ## ZPay -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

def invoice (p : Row (Point (ZMod r))) (n : V) (f : Blocks r) (w : D.s.Noise) : ℝ :=
  if ok p then allowance p n * ∏ j, gate D n p j (f j,w j) else 0

lemma invoice_nn (p : Row (Point (ZMod r))) (n : V) (f : Blocks r) (w : D.s.Noise) :
    0 ≤ invoice D p n f w := by
  rw [invoice]
  split
  · exact mul_nonneg (allowance_nn ..) (prod_nonneg (fun _ _ => gate_nn ..))
  exact le_rfl

lemma invoice_dominates (f : Blocks r) (x : D.Sources) {n : V}
    (h : n ∈ candidates (turn D f) x) (v : Act.zeroSlice (turn D f) x n ≠ 0) :
    n ∈ eligibleN r ∧ Act.zeroSlice (turn D f) x n ≤
      invoice D (D.inputs x) n f (D.noise x) := by
  have a : short (turn D f) n ∧ Large.sigma n=0 := by
    by_contra t
    exact v (if_neg t)
  have b : ticket (turn D f) x n ≠ 0 := by
    intro t
    exact v (by rw [Act.zeroSlice,if_pos a,t,zero_div,mul_zero])
  have g := good_candidate (turn D f) h b a.2
  refine ⟨good_iff.mpr g,?_⟩
  obtain ⟨_,_,_,u,y,_⟩ := mem_filter.mp h
  have z : ok (D.inputs x) := ⟨y.2.1,y.2.2.1⟩
  rw [Act.zeroSlice,if_pos a,invoice,if_pos z,prod_eq_one (fun j _ =>
    gate_ok D (x:=x) (f:=f) a.2 u j),mul_one]
  exact pay (turn D f) h g.lower

lemma extend {α : Type} {S T : Finset α} {f g : α → ℝ}
    (h : ∀ a ∈ S, f a ≠ 0 → a ∈ T ∧ f a ≤ g a) (p : ∀ a, 0 ≤ g a) :
    ∑ a ∈ S, f a ≤ ∑ a ∈ T, g a := by
  let U := S.filter fun a => f a≠0
  have t : U ⊆ T := fun a y => (h a (mem_filter.mp y).1 (mem_filter.mp y).2).1
  have v : ∑ a ∈ U, f a = ∑ a ∈ S, f a := by
    apply sum_subset (filter_subset _ _)
    intro a e u
    by_contra k
    exact u (mem_filter.mpr ⟨e,k⟩)
  rw [← v]
  exact (sum_le_sum fun a y => (h a (mem_filter.mp y).1 (mem_filter.mp y).2).2).trans
    (sum_le_sum_of_subset_of_nonneg t (fun a _ _ => p a))

def byLabel (p : Row (Point (ZMod r))) (f : Blocks r) :=
  ∑ n ∈ eligibleN r, ∑ w, invoice D p n f w

lemma by_label (f : Blocks r) :
    Act.zeroPart (turn D f) ≤ ∑ a : Row ↥D.S, ∑ b : Row ↥D.S, byLabel D (labels a b) f := by
  change (∑ x : D.Sources, ∑ n ∈ candidates (turn D f) x, Act.zeroSlice (turn D f) x n) ≤ _
  rw [← Equiv.sum_comp (DivMean.perm D).symm,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  rw [byLabel,sum_comm (s:=eligibleN r)]
  apply sum_le_sum
  intro w _
  let x := (DivMean.perm D).symm ((a,b),w)
  exact extend (fun _ => invoice_dominates D f x) (fun _ => invoice_nn ..)

end
end Heal.Split.Closing

/-! ## ZFinish -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


variable {r : ℕ} [hr : Fact r.Prime] (D : Scheme r)

lemma invoice_avg (p : Row (Point (ZMod r))) (n : V) :
    avg (fun f => ∑ w, invoice D p n f w) =
      estimate D p n * (D.s.F:ℝ)^3 := by
  haveI := noise_positive D
  rw [avg_total (invoice D p n),DivMean.noise_card,Nat.cast_pow]
  congr 1
  by_cases h : ok p
  · unfold invoice estimate panel
    simp only [if_pos h,avg_mul]
  simp only [invoice,estimate,if_neg h,avg,sum_const_zero,zero_div]

lemma label_avg (p : Row (Point (ZMod r))) :
    avg (byLabel D p) = normalMean D p * (D.s.F:ℝ)^3 := by
  unfold byLabel normalMean
  rw [avg_sum,sum_mul]
  exact sum_congr rfl (fun n _ => invoice_avg D p n)

lemma tuple_bound :
    zeroAverage D ≤ ∑ a : Row ↥D.S, ∑ b : Row ↥D.S,
      normalMean D (labels a b) * (D.s.F:ℝ)^3 := by
  apply (avg_mono (by_label D)).trans_eq
  rw [avg_sum]
  apply sum_congr rfl
  intro a _
  rw [avg_sum]
  exact sum_congr rfl (fun _ _ => label_avg D _)

def finalC : ℝ := aggregateC * 8554^2

lemma finalC_pos : 0<finalC := by unfold finalC aggregateC unitC factorC absorbC;positivity

lemma wide (p : Row (Point (ZMod r))) (a : ∀ i, Grid D.S (p i)) :
    avg (fun z => normalMean (assemble D z) p * ((assemble D z).s.F:ℝ)^3) ≤
      aggregateC * DivMean.basicCost D.s p := by
  have e (z : Supply r) : (assemble D z).s.F = D.s.F :=
    (assemble D z).u.volume.trans D.u.volume.symm
  simp only [e,avg_right]
  apply (mul_le_mul_of_nonneg_right (per_label D a) (by positivity)).trans_eq
  unfold DivMean.basicCost
  push_cast
  ring

theorem zero_total :
    (r:ℝ)^2 * sourceAvg D ≤ finalC * D.size := by
  have b : sourceAvg D ≤ avg (fun z : Supply r =>
      ∑ a : Row ↥D.S, ∑ b : Row ↥D.S,
        normalMean (assemble D z) (labels a b) * ((assemble D z).s.F:ℝ)^3) :=
    avg_mono (fun z => tuple_bound (assemble D z))
  rw [avg_sum] at b
  have e : sourceAvg D ≤ aggregateC * DivMean.unitSum D := by
    apply b.trans
    rw [DivMean.unitSum,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro a _
    rw [avg_sum,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro d _
    exact wide D (labels a d) (fun i => ⟨(a i).property,(d i).property⟩)
  have g : (r:ℝ)^2 * DivMean.unitSum D ≤ 8554^2*(D.size:ℝ) := by exact_mod_cast DivMean.units D
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg (r:ℝ))).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left g (mul_nonneg (by norm_num) unit_nn)).trans_eq
    (by unfold finalC aggregateC;ring)

lemma size_same (z : Supply r) : (assemble D z).size = D.size := by
  rw [Scheme.size,Scheme.size,(assemble D z).u.volume,D.u.volume]
  rfl

theorem zero_supply : ZeroSupply := by
  refine ⟨finalC,finalC_pos,start,?_⟩
  intro r a h b
  obtain ⟨D⟩ := ready a b
  haveI := tuple_exists (start_ok D) D.u.pos D.u.le
  obtain ⟨z,e⟩ := avg_witness (fun z => zeroAverage (assemble D z))
  refine ⟨assemble D z,?_⟩
  rw [size_same]
  exact (mul_le_mul_of_nonneg_left e (sq_nonneg (r:ℝ))).trans (zero_total D)

theorem heilbronn :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Select.Config n (K * Select.target n) :=
  from_zero zero_supply

end
end Heal.Split.Closing

/-! ## ZExplicit -/

namespace Heal.Split.Closing
open Finset Action Count Sample Large Ex Random Progression
open scoped Classical
noncomputable section


theorem short_supply : ShortSupply := by
  obtain ⟨C,c,r₀,z⟩ := zero_supply
  let A := wholeActive+C
  have p : 0<A := add_pos_of_nonneg_of_pos (mul_nonneg ceiling_nn (by norm_num)) c
  have h := Act.lump_pos
  have b : 0 < DivMean.rankConstant := by unfold DivMean.rankConstant;positivity
  refine ⟨10*(A+Act.lump*(DivMean.rankConstant+A)),by positivity,r₀,?_⟩
  intro r v k t
  obtain ⟨D,e⟩ := z r v k t
  obtain ⟨f,y,w⟩ := choose_turn D e
  refine ⟨turn D f,?_⟩
  rw [Act.short_eq,mul_left_comm,mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add w (Act.nonzero_mean (turn D f) y))
    (by norm_num : (0:ℝ)≤10)).trans_eq (by rw [show (turn D f).size=D.size from rfl];unfold A;ring)

theorem estimates : Sample.Remaining := by
  obtain ⟨A,u,r₀,t⟩ := short_supply
  have c := bound_pos
  have d := exact_pos
  have e := ex_pos
  have v : 0<fullConstant := by
    unfold fullConstant countConstant DivMean.rankConstant
    positivity
  refine ⟨DivMean.constant,fullConstant+(Large.bound*(A+exConstant)+exactConstant),
    DivMean.const_pos,by positivity,r₀,?_⟩
  intro r g h j
  obtain ⟨D,b⟩ := t r g h j
  refine ⟨D,DivMean.divisor_estimate D,Large.singular D ?_⟩
  rw [NormalCost,incidence_eq,mul_add,add_mul]
  exact add_le_add b (exceptional_bound D)

theorem equation16 :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ h : Fact r.Prime,
      r%3=1 → ∃ D : @Scheme r h,
        c*D.P ≤ avg (fun z : D.seed => ((D.points z).card:ℝ)) ∧
        avg (fun z : D.seed => ((Select.bad (D.points z) (D.s.L/2)).card:ℝ)) ≤ C*D.P := by
  obtain ⟨B,C,v,w,r₀,t⟩ := estimates
  have u := Scheme.coeff_pos
  have d := debit_pos
  refine ⟨1/(debit:ℝ),Scheme.coefficient*B+C,by positivity,by positivity,r₀,?_⟩
  intro r g h j
  obtain ⟨D,l,k⟩ := t r g h j
  exact ⟨D,D.moments16.1,D.moments16.2.le.trans (D.transfer v w l k)⟩

theorem moment_supply : Select.MomentSupply := Sample.supply (remaining_budget estimates)

/-- The unit-square result without any construction-specific predicates. -/
theorem unit_square :
    ∃ K : ℝ, 0<K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ P : Finset (ℝ × ℝ), P.card=n ∧
        (∀ p ∈ P, 0≤p.1 ∧ p.1<1 ∧ 0≤p.2 ∧ p.2<1) ∧
        ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a≠b → a≠c → b≠c →
          K * ((n:ℝ)^(-2+17/1494:ℝ) / Real.log n ^ (19/1494:ℝ)) ≤
            |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)| / 2 := by
  obtain ⟨K,k,n₀,h⟩ := heilbronn
  refine ⟨K,k,n₀,?_⟩
  intro n a
  obtain ⟨P,d,b,w⟩ := h n a
  refine ⟨P,d,b,?_⟩
  intro x g y f z t l u v
  have inj : Function.Injective (![x,y,z] : Fin 3 → ℝ × ℝ) := by
    intro i j e
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      first | rfl | exact (l e).elim | exact (u e).elim | exact (v e).elim |
        exact (l e.symm).elim | exact (u e.symm).elim | exact (v e.symm).elim
  apply w _ inj
  intro i
  rcases cases3 i with rfl|rfl|rfl
  · exact g
  · exact f
  exact t

end
end Heal.Split.Closing
