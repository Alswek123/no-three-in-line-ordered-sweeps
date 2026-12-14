import Problem
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Monochromatic diagonal-hyperbola lifts. The conclusion is in integer
coordinates, for every odd prime and either colour of the 2p by 2p board. -/

namespace Prellberg.Conic

abbrev Point := ℤ × ℤ

def U (a : Point) := a.1 + a.2
def V (a : Point) := a.1 - a.2

def det (a b c : Point) : ℤ :=
  (b.1 - a.1)*(c.2 - a.2) - (c.1 - a.1)*(b.2 - a.2)

def noThree (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0

variable {p : ℕ} [Fact p.Prime] {e : ℤ}

def sites (p : ℕ) [Fact p.Prime] (e : ℤ) : Finset Point :=
  (cells (2*p) e).filter (fun a => (U a : ZMod p) * (V a : ZMod p) = 1)

lemma spec {a : Point} (h : a ∈ sites p e) :
    0 ≤ a.1 ∧ a.1 < 2*(p:ℤ) ∧ 0 ≤ a.2 ∧ a.2 < 2*(p:ℤ) ∧
    U a % 2 = e ∧ (U a : ZMod p) * (V a : ZMod p) = 1 := by
  simp only [sites, cells, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
    Nat.cast_mul, Nat.cast_ofNat] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2.1,h.1.1.2.2,h.1.2,h.2⟩

lemma modularTriple {K : Type} [Field K] (a b c d e f : K)
    (ha : a*b = 1) (hc : c*d = 1) (he : e*f = 1)
    (hz : (c-a)*(f-b) - (e-a)*(d-b) = 0) :
    a=c ∨ a=e ∨ c=e := by
  have na := left_ne_zero_of_mul_eq_one ha
  have nc := left_ne_zero_of_mul_eq_one hc
  have ne := left_ne_zero_of_mul_eq_one he
  have hb : b=a⁻¹ := mul_left_cancel₀ na (ha.trans (mul_inv_cancel₀ na).symm)
  have hd : d=c⁻¹ := mul_left_cancel₀ nc (hc.trans (mul_inv_cancel₀ nc).symm)
  have hf : f=e⁻¹ := mul_left_cancel₀ ne (he.trans (mul_inv_cancel₀ ne).symm)
  rw [hb,hd,hf] at hz
  field_simp at hz
  have t : (a-c)*(a-e)*(c-e) = 0 := by
    apply mul_left_cancel₀ na
    linear_combination -hz
  simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using t

lemma separation (hp : p % 2 = 1) {x y : ℤ} (h : (x : ZMod p) = (y : ZMod p))
    (par : x % 2 = y % 2) (l : -(4*(p:ℤ)) < y-x) (r : y-x < 4*(p:ℤ)) :
    x = y ∨ x = y + 2*p ∨ x = y - 2*p := by
  obtain ⟨k,hk⟩ := ((ZMod.intCast_eq_intCast_iff x y p).mp h).dvd
  have pos : 0 < (p:ℤ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have spec : -4 < k ∧ k < 4 := by
    rw [hk] at l r
    constructor
    · exact lt_of_mul_lt_mul_left (by nlinarith : (p:ℤ)*(-4) < p*k) pos.le
    · exact lt_of_mul_lt_mul_left (by nlinarith : (p:ℤ)*k < p*4) pos.le
  have m : (y-x)%2=0 := by omega
  rw [hk,Int.mul_emod] at m
  have modp : (p:ℤ)%2=1 := by omega
  rw [modp,one_mul,Int.emod_emod] at m
  have cases : k = -2 ∨ k = 0 ∨ k = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> omega

lemma positions (hp : p % 2 = 1) {a b : Point}
    (ha : a ∈ sites p e) (hb : b ∈ sites p e) (h : (U a : ZMod p) = U b) :
    (U a = U b ∨ U a = U b + 2*p ∨ U a = U b - 2*p) ∧
    (V a = V b ∨ V a = V b + 2*p ∨ V a = V b - 2*p) := by
  obtain ⟨ax,ax',ay,ay',ae,a1⟩ := spec ha
  obtain ⟨bx,bx',by0,by',be,b1⟩ := spec hb
  have hv : (V a : ZMod p) = V b := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one a1)
    rw [a1,h,b1]
  change (a.1+a.2)%2 = e at ae
  change (b.1+b.2)%2 = e at be
  exact ⟨separation hp h (by unfold U; omega) (by unfold U; omega) (by unfold U; omega),
    separation hp hv (by unfold V; omega) (by unfold V; omega) (by unfold V; omega)⟩

lemma sameU {a b : Point} (ha : a ∈ sites p e) (hb : b ∈ sites p e)
    (h : V a = V b) : (U a : ZMod p) = U b := by
  have ma := (spec ha).2.2.2.2.2
  have mb := (spec hb).2.2.2.2.2
  apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one ma)
  rw [ma,h,mb]

lemma liftPair (hp : p % 2 = 1) {a b : Point}
    (ha : a ∈ sites p e) (hb : b ∈ sites p e) (h : (U a : ZMod p) = U b) :
    U a = U b ∨ V a = V b := by
  have z := positions hp ha hb h
  obtain ⟨ax,ax',ay,ay',_⟩ := spec ha
  obtain ⟨bx,bx',by0,by',_⟩ := spec hb
  unfold U V at z ⊢
  omega

lemma distinct {a b : Point} (ne : a ≠ b) (u : U a = U b) : V a ≠ V b := by
  intro v
  apply ne
  unfold U V at *
  exact Prod.ext (by omega) (by omega)

lemma badPair (hp : p % 2 = 1) {a b c : Point}
    (ha : a ∈ sites p e) (hb : b ∈ sites p e) (hc : c ∈ sites p e)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : (U a : ZMod p) = U b) (hd : det a b c = 0) : False := by
  have d : (U b-U a)*(V c-V a)-(U c-U a)*(V b-V a) = 0 := by
    unfold U V
    unfold det at hd
    linear_combination -2*hd
  have zab := positions hp ha hb h
  rcases liftPair hp ha hb h with u | v
  · have v' : V b ≠ V a := (distinct ab u).symm
    have u' : U c = U a := by
      rw [←u,sub_self,zero_mul,zero_sub,neg_eq_zero] at d
      exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right (sub_ne_zero.mpr v'))
    have zac := positions hp ha hc (congrArg (fun z : ℤ => (z : ZMod p)) u'.symm)
    have zbc := positions hp hb hc (h.symm.trans (congrArg (fun z : ℤ => (z : ZMod p)) u'.symm))
    have h₁ := distinct ab u
    have h₂ := distinct ac u'.symm
    have h₃ := distinct bc (u.symm.trans u'.symm)
    omega
  · have u' : U b ≠ U a := fun q => distinct ab q.symm v
    have v' : V c = V a := by
      rw [←v,sub_self,mul_zero,sub_zero] at d
      exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr u'))
    have zac := positions hp ha hc (sameU ha hc v'.symm)
    have zbc := positions hp hb hc (sameU hb hc (v.symm.trans v'.symm))
    have h₂ : U a ≠ U c := fun z => distinct ac z v'.symm
    have h₃ : U b ≠ U c := fun z => distinct bc z (v.symm.trans v'.symm)
    omega

theorem no_three (hp : p % 2 = 1) (e : ℤ) : noThree (sites p e) := by
  intro a ha b hb c hc ab ac bc hd
  have d : (U b-U a)*(V c-V a)-(U c-U a)*(V b-V a) = 0 := by
    unfold U V
    unfold det at hd
    linear_combination -2*hd
  have dm := congrArg (fun z : ℤ => (z : ZMod p)) d
  push_cast at dm
  rcases modularTriple _ _ _ _ _ _ (spec ha).2.2.2.2.2
      (spec hb).2.2.2.2.2 (spec hc).2.2.2.2.2 dm with h | h | h
  · exact badPair hp ha hb hc ab ac bc h hd
  · apply badPair hp ha hc hb ac ab bc.symm h
    unfold det at hd ⊢
    linear_combination -hd
  · apply badPair hp hb hc ha bc ab.symm ac.symm h
    unfold det at hd ⊢
    linear_combination hd

def code (p : ℕ) (a : Point) : ZMod p × Bool :=
  ((U a : ZMod p),decide (a.1 < (p:ℤ)))

lemma code_unique (hp : p % 2 = 1) {a b : Point} (ha : a ∈ sites p e)
    (hb : b ∈ sites p e) (h : code p a = code p b) : a = b := by
  have u := congrArg Prod.fst h
  have k : decide (a.1 < (p:ℤ)) = decide (b.1 < (p:ℤ)) := congrArg Prod.snd h
  have same : a.1 < (p:ℤ) ↔ b.1 < (p:ℤ) := by
    by_cases h : a.1 < (p:ℤ) <;> by_cases g : b.1 < (p:ℤ) <;> simp [h,g] at k ⊢
  have t := positions hp ha hb u
  have z := liftPair hp ha hb u
  obtain ⟨ax,ax',ay,ay',_⟩ := spec ha
  obtain ⟨bx,bx',by0,by',_⟩ := spec hb
  unfold U V at t z
  exact Prod.ext (by omega) (by omega)

lemma chooseX (r : ZMod p) (b : Bool) :
    ∃ x : ℤ, 0 ≤ x ∧ x < 2*(p:ℤ) ∧ (x : ZMod p) = r ∧ decide (x < (p:ℤ)) = b := by
  have t := r.val_lt
  cases b
  · refine ⟨r.val+(p:ℤ),by omega,by omega,?_,decide_eq_false_iff_not.mpr (by omega)⟩
    simp
  · refine ⟨r.val,by omega,by omega,?_,decide_eq_true (by omega)⟩
    simp

lemma chooseY (hp : p % 2 = 1) (he : e=0 ∨ e=1) (x : ℤ) (r : ZMod p) :
    ∃ y : ℤ, 0 ≤ y ∧ y < 2*(p:ℤ) ∧ (y : ZMod p) = r ∧ (x+y)%2=e := by
  have t := r.val_lt
  by_cases h : (x+(r.val:ℤ))%2=e
  · exact ⟨r.val,by omega,by omega,by simp,h⟩
  · exact ⟨r.val+(p:ℤ),by omega,by omega,by simp,by omega⟩

lemma code_exists (hp : p % 2 = 1) (he : e=0 ∨ e=1) (u : ZMod p) (hu : u ≠ 0)
    (b : Bool) : ∃ a ∈ sites p e, code p a = (u,b) := by
  have tp : 2 < p := by
    have := (Fact.out : Nat.Prime p).two_le
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have v := ZMod.val_natCast_of_lt tp
    norm_num at v
    intro eq
    simp [eq] at v
  obtain ⟨x,x0,xp,hx,xb⟩ := chooseX ((u+u⁻¹)/2) b
  obtain ⟨y,y0,yp,hy,ye⟩ := chooseY hp he x ((u-u⁻¹)/2)
  have hu' : (U (x,y) : ZMod p) = u := by
    change ((x+y:ℤ) : ZMod p) = u
    rw [Int.cast_add, hx, hy]
    field_simp
    ring
  have hv' : (V (x,y) : ZMod p) = u⁻¹ := by
    change ((x-y:ℤ) : ZMod p) = u⁻¹
    rw [Int.cast_sub, hx, hy]
    field_simp
    ring
  refine ⟨(x,y),?_,Prod.ext hu' xb⟩
  simp only [sites, cells, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
    Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨⟨⟨⟨x0,xp⟩,y0,yp⟩,ye⟩,by rw [hu',hv',mul_inv_cancel₀ hu]⟩

theorem count (hp : p % 2 = 1) (he : e=0 ∨ e=1) : (sites p e).card = 2*(p-1) := by
  let T := ((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ (Finset.univ : Finset Bool)
  have card : (sites p e).card = T.card := by
    apply Finset.card_bij (fun a _ => code p a)
    · intro a ha
      have hn := left_ne_zero_of_mul_eq_one (spec ha).2.2.2.2.2
      exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩,Finset.mem_univ _⟩
    · exact fun _ ha _ hb h => code_unique hp ha hb h
    · rintro ⟨u,b⟩ h
      have hu : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp h).1).1
      obtain ⟨a,ha,ae⟩ := code_exists hp he u hu b
      exact ⟨a,ha,ae⟩
  rw [card]
  simp [T,Finset.card_erase_of_mem,ZMod.card,mul_comm]

/-- Actual sites, no three collinear in the ordinary integer determinant sense. -/
theorem monochrome (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1)
    (e : ℤ) (he : e=0 ∨ e=1) :
    ∃ S : Finset (ℤ × ℤ), S ⊆ cells (2*p) e ∧ S.card = 2*(p-1) ∧ noThree S :=
  ⟨sites p e,Finset.filter_subset _ _,count hp he,no_three hp e⟩

#print axioms count
#print axioms no_three
#print axioms monochrome

end Prellberg.Conic
