import CurveModels
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! ## Rows -/

namespace Curve
open MvPolynomial Finset
noncomputable section
variable {D H h t p : ℕ} {x y : Site}

def entry (x y : Site) (c : Col D) : ℤ :=
  (step x y 0 ^ (D - indexB c) * step x y 1 ^ indexB c) * (y 0-x 0)^layer c

lemma entry_polynomial (x y : Site) (c : Col D) :
    (common x y:ℤ)^D * entry x y c = eval y (translated x (mon c)) := by
  simp only [entry,translated,mon,exps0,exps1,map_mul,map_sub,map_pow,eval_X,eval_C]
  have a : (common x y:ℤ)^D =
      (common x y:ℤ)^(D-indexB c) * (common x y:ℤ)^indexB c := by
    rw [← pow_add,Nat.sub_add_cancel (index_le c)]
  rw [a,pow_add]
  calc
    _ = ((common x y:ℤ)*step x y 0)^(D-indexB c) * (y 0-x 0)^layer c *
          ((common x y:ℤ)*step x y 1)^indexB c := by rw [mul_pow,mul_pow]; ring
    _ = _ := by rw [step_mul,step_mul]

lemma entry_bound (hh : 2 ≤ h) (a : InBox h t x) (b : InBox h t y) (ne : y ≠ x)
    (small : height x y ≤ H) (c : Col D) :
    (entry x y c).natAbs ≤ H^D*h^(t+1) := by
  unfold entry
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  apply Nat.mul_le_mul
  · apply (Nat.mul_le_mul (Nat.pow_le_pow_left ((step_le ne 0).trans small) _)
      (Nat.pow_le_pow_left ((step_le ne 1).trans small) _)).trans
    rw [← pow_add,Nat.sub_add_cancel (index_le c)]
  · have l := layer_lt c
    have u : layer c = 0 ∨ layer c = 1 := by omega
    rcases u with u|u
    · rw [u,pow_zero]; exact one_le_pow₀ (by omega)
    · rw [u,pow_one]; exact (delta_le x y 0).trans (span_le hh a b)

lemma entry_relation (x y : Site) (v : Col D → ℤ)
    (r : ∑ c, entry x y c * v c = 0) :
    eval (rat y) (project (rat x) (fun c => (v c:ℚ))) = 0 := by
  have e : ∑ c, eval y (translated x (mon c)) * v c = 0 := by
    simp_rw [← entry_polynomial,mul_assoc]
    rw [← mul_sum,r,mul_zero]
  have b := congrArg (fun a : ℤ => (a:ℚ)) e
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero] at b
  rw [project,map_sum]
  refine Eq.trans (sum_congr rfl ?_) b
  intro c _
  simp only [translated,map_mul,eval_C,map_pow,map_sub,eval_X,rat,Int.cast_mul,
    Int.cast_pow,Int.cast_sub]
  ring

theorem entry_div (hp : p.Prime) {F : Form ℤ} {l : Fin 2} (x : Site)
    (z : Col D → Site) (same : ∀ r s, Same (p:ℤ) (z r) (z s))
    (zero : ∀ r, eval (z r) F = 0) (sm : ∀ r, ¬ (p:ℤ) ∣ eval (z r) (pderiv l F))
    (ok : ∀ r, ¬ p ∣ common x (z r)) :
    (p:ℤ)^((2*(D+1)).choose 2) ∣ (sample (entry (D:=D) x) z).det := by
  have pp := Nat.prime_iff_prime_int.mp hp
  obtain ⟨i,ij⟩ : ∃ i : Fin 2, i ≠ l := exists_ne _
  let P := fun c : Col D => translated x (mon c)
  let v := fun r => (common x (z r):ℤ)^D
  have a := det_dvd pp ij (dvd_refl _) (pow_one (p:ℤ)) F z P same zero sm
  have e : values z P = Matrix.of fun r c => v r * sample (entry x) z r c := by
    ext r c
    exact (entry_polynomial _ _ _).symm
  rw [e,Matrix.det_mul_column] at a
  apply pp.pow_dvd_of_dvd_mul_left _ _ a
  rw [pp.dvd_finset_prod_iff]
  rintro ⟨i,_,d⟩
  exact ok i (Int.natCast_dvd_natCast.mp (pp.dvd_of_dvd_pow d))

end
end Curve

/-! ## Class -/

namespace Curve
open MvPolynomial Finset
noncomputable section

variable {D H h t p : ℕ} {x : Site}

lemma pair_exponent (D : ℕ) : D*(2*(D+1)) ≤ (2*(D+1)).choose 2 := by
  rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0<2)]
  rw [show 2*(D+1)-1 = 2*D+1 by omega]
  nlinarith

lemma determinant_gap (hh : 2 ≤ h) (hH : 1 ≤ H) (hp : h*H ≤ p)
    (tD : t+2 ≤ D) (fact : (2*(D+1)).factorial ≤ h) :
    (2*(D+1)).factorial * (H^D*h^(t+1))^(2*(D+1)) <
      p^((2*(D+1)).choose 2) := by
  let m := 2*(D+1)
  have a : 1+(t+1)*m < D*m := by unfold m; nlinarith
  calc
    _ ≤ h * (H^D*h^(t+1))^m := Nat.mul_le_mul_right _ fact
    _ = h^(1+(t+1)*m) * H^(D*m) := by rw [pow_add,pow_one,pow_mul,pow_mul,mul_pow]; ring
    _ < h^(D*m)*H^(D*m) := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by omega) a) (by positivity)
    _ = (h*H)^(D*m) := (mul_pow _ _ _).symm
    _ ≤ p^(D*m) := Nat.pow_le_pow_left hp _
    _ ≤ _ := Nat.pow_le_pow_right (by nlinarith : 0<p) (pair_exponent D)

lemma class_drop (hh : 2 ≤ h) (hH : 1 ≤ H) (hp : p.Prime) (large : h*H ≤ p)
    (tD : t+2 ≤ D) (fact : (2*(D+1)).factorial ≤ h)
    {P : Form ℤ} {l : Fin 2} (a : InBox h t x) (S : Finset Site)
    (b : ∀ y ∈ S, InBox h t y) (ne : ∀ y ∈ S, y ≠ x) (small : ∀ y ∈ S, height x y ≤ H)
    (same : ∀ y ∈ S, ∀ z ∈ S, Same (p:ℤ) y z)
    (zero : ∀ y ∈ S, eval y P = 0) (sm : ∀ y ∈ S, ¬ (p:ℤ) ∣ eval y (pderiv l P))
    (ok : ∀ y ∈ S, ¬p ∣ common x y) :
    DropRank (fun y : S => entry (D:=D) x y.val) := by
  intro r
  have dv := entry_div hp x (fun i => (r i).val)
    (fun i j => same _ (r i).property _ (r j).property)
    (fun i => zero _ (r i).property) (fun i => sm _ (r i).property)
    (fun i => ok _ (r i).property)
  let M := sample (fun y : S => entry (D:=D) x y.val) r
  have bnd : M.det.natAbs < p^((2*(D+1)).choose 2) :=
    (det_bound M (fun i c => entry_bound hh a (b _ (r i).property) (ne _ (r i).property)
      (small _ (r i).property) c)).trans_lt (determinant_gap hh hH large tD fact)
  by_contra h
  have d : p^((2*(D+1)).choose 2) ∣ M.det.natAbs :=
    Int.natCast_dvd.mp (by rw [Nat.cast_pow]; exact dv)
  exact (not_le.mpr bnd) (Nat.le_of_dvd (Int.natAbs_pos.mpr h) d)

theorem class_card (hh : 2 ≤ h) (hH : 1 ≤ H) (hp : p.Prime) (large : h*H ≤ p)
    (tD : t+2 ≤ D) (fact : (2*(D+1)).factorial ≤ h)
    {F : RF} (ir : Irreducible F) (deg : 3 ≤ F.totalDegree)
    (zx : eval (rat x) F = 0) (sx : Smooth F (rat x))
    {P : Form ℤ} {l : Fin 2} (a : InBox h t x) (S : Finset Site)
    (zf : ∀ y ∈ S, eval (rat y) F = 0)
    (b : ∀ y ∈ S, InBox h t y) (ne : ∀ y ∈ S, y ≠ x) (small : ∀ y ∈ S, height x y ≤ H)
    (same : ∀ y ∈ S, ∀ z ∈ S, Same (p:ℤ) y z)
    (zero : ∀ y ∈ S, eval y P = 0) (sm : ∀ y ∈ S, ¬ (p:ℤ) ∣ eval y (pderiv l P))
    (ok : ∀ y ∈ S, ¬p ∣ common x y) :
    S.card ≤ F.totalDegree*(D+1) := by
  have drop := class_drop hh hH hp large tD fact a S b ne small same zero sm ok
  have size (i : S) (c : Col D) :
      (entry x i.val c).natAbs ≤ (max (2*(D+1)) (H^D*h^(t+1)))^1 := by
    rw [pow_one]
    exact (entry_bound hh a (b _ i.property) (ne _ i.property) (small _ i.property) c).trans
      (le_max_right _ _)
  obtain ⟨v,nz,r,_⟩ := kernel (by omega) (le_max_left _ _) _ drop 1 size
  have nv : (fun c => (v c:ℚ)) ≠ 0 := by
    intro e
    apply nz
    funext c
    exact_mod_cast (show (v c:ℚ) = 0 from congrFun e c)
  have bnd := projection_bound (z:=fun y : S => rat y.val) ir deg zx sx
    (rat_inj.comp Subtype.val_injective) (fun y => zf _ y.property) nv
    (fun y => entry_relation _ _ _ (r y))
  simpa only [Fintype.card_coe] using bnd

end
end Curve

/-! ## Primes -/

namespace Curve
open Finset

def fee : ℕ → ℕ
  | 0 => 2
  | t+1 => 2+2*fee t

/-- A finite collection of Bertrand intervals suffices. Each time a point is
missed, divide its obstruction by the chosen prime and recurse. -/
theorem avoid {I : Type} (t : ℕ) {h : ℕ} (hh : 2 ≤ h)
    {N B : ℕ} (hn : h ≤ N) (S : Finset I) (f : I → ℕ)
    (pos : ∀ i ∈ S, 0 < f i) (b : ∀ i ∈ S, f i ≤ h^t)
    (good : ∀ p : ℕ, p.Prime → N < p →
      (S.filter fun i => ¬p ∣ f i).card ≤ p*B) :
    S.card ≤ fee t * N * B := by
  classical
  induction t generalizing S N f with
  | zero =>
    obtain ⟨p,hp,np,pn⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
    have a : (S.filter fun i => ¬p ∣ f i) = S := by
      apply filter_true_of_mem
      intro i hi d
      have := Nat.le_of_dvd (pos i hi) d
      have u := b i hi
      rw [pow_zero] at u
      omega
    have c := good _ hp np
    rw [a] at c
    exact c.trans (Nat.mul_le_mul_right _ pn)
  | succ t ih =>
    obtain ⟨p,hp,np,pn⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
    let T := S.filter fun i => p ∣ f i
    let g := fun i => f i / p
    have dv (i : I) (hi : i ∈ T) : p * g i = f i :=
      Nat.mul_div_cancel' (mem_filter.mp hi).2
    have pos' (i : I) (hi : i ∈ T) : 0 < g i := by
      have z := pos i (mem_filter.mp hi).1
      rw [← dv i hi] at z
      exact Nat.pos_of_mul_pos_left z
    have size (i : I) (hi : i ∈ T) : g i ≤ h^t := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      rw [dv i hi]
      apply (b i (mem_filter.mp hi).1).trans
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    have small : T.card ≤ fee t * (2*N) * B := by
      apply ih (by omega) T g pos' size
      intro q hq nq
      apply le_trans _ (good q hq (by omega))
      apply card_le_card
      intro i hi
      obtain ⟨ht,no⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨(mem_filter.mp ht).1,?_⟩
      rw [← dv i ht]
      intro d
      have := Nat.le_of_dvd hp.pos ((hq.dvd_mul.mp d).resolve_right no)
      omega
    have a := (good _ hp np).trans (Nat.mul_le_mul_right B pn)
    have e : T.card + (S.filter fun i => ¬p ∣ f i).card = S.card :=
      filter_card_add_filter_neg_card_eq_card (fun i => p ∣ f i)
    rw [← e,fee]
    exact (Nat.add_le_add small a).trans (by ring_nf; exact le_rfl)

end Curve

/-! ## Good -/

namespace Curve
open MvPolynomial Finset
noncomputable section

def threshold (d t : ℕ) := 2 + d + width d + (2*(t+2+1)).factorial

structure Setup (h t d : ℕ) (F : RF) (S : Finset Site) : Prop where
  size : threshold d t ≤ h
  ir : Irreducible F
  large : 3 ≤ d
  deg : F.totalDegree = d
  box : ∀ y ∈ S, InBox h t y
  zero : ∀ y ∈ S, eval (rat y) F = 0

variable {h t d H p : ℕ} {P : Form ℤ} {l : Fin 2} {F : RF} {x : Site} {S : Finset Site}

lemma Setup.le (a : Setup h t d F S) : 2 ≤ h ∧ d ≤ h ∧ width d ≤ h ∧
    (2*(t+2+1)).factorial ≤ h := by
  have b := a.size
  unfold threshold at b
  omega

def badFactor (x : Site) (P : Form ℤ) (l : Fin 2) (y : Site) :=
  common x y * (eval y (pderiv l P)).natAbs

lemma good_at_prime (a : Setup h t d F S) (hx : x ∈ S) (sm : Smooth F (rat x))
    (z : ∀ y ∈ S, eval y P = 0) (dp : P.totalDegree ≤ d)
    (hH : 1 ≤ H) (hp : p.Prime) (big : h*H ≤ p)
    (T : Finset Site) (sub : T ⊆ S) (ne : ∀ y ∈ T, y ≠ x)
    (small : ∀ y ∈ T, height x y ≤ H) (ok : ∀ y ∈ T, ¬p ∣ badFactor x P l y) :
    T.card ≤ p*(d*(d*(t+2+1))) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,il⟩ : ∃ i : Fin 2, i ≠ l := exists_ne _
  have u (y : Site) (hy : y ∈ T) : ¬ (p:ℤ) ∣ eval y (pderiv l P) :=
    fun e => ok y hy (dvd_mul_of_dvd_right (Int.natCast_dvd.mp e) _)
  have g (y : Site) (hy : y ∈ T) : ¬p ∣ common x y :=
    fun e => ok y hy (dvd_mul_of_dvd_left e _)
  let r := residue p i l
  have c : (T.image r).card ≤ p*d :=
    (residue_count il P T (fun y hy => z y (sub hy)) u).trans (Nat.mul_le_mul_left _ dp)
  have fibers (b : ZMod p × ZMod p) :
      (T.filter fun y => r y = b).card ≤ d*(t+2+1) := by
    rw [← a.deg]
    apply class_card a.le.1 hH hp big (le_refl _) a.le.2.2.2 a.ir
      (a.deg.symm ▸ a.large) (a.zero x hx) sm (P:=P) (l:=l) (a.box x hx)
    · exact fun y hy => a.zero y (sub (mem_filter.mp hy).1)
    · exact fun y hy => a.box y (sub (mem_filter.mp hy).1)
    · exact fun y hy => ne y (mem_filter.mp hy).1
    · exact fun y hy => small y (mem_filter.mp hy).1
    · exact fun y hy w hw => residue_same il ((mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm)
    · exact fun y hy => z y (sub (mem_filter.mp hy).1)
    · exact fun y hy => u y (mem_filter.mp hy).1
    · exact fun y hy => g y (mem_filter.mp hy).1
  rw [card_eq_sum_card_fiberwise (t:=T.image r) (f:=r) (fun y hy => mem_image_of_mem r hy)]
  apply (sum_le_sum (fun y _ => fibers y)).trans
  rw [sum_const,smul_eq_mul,← mul_assoc p]
  exact Nat.mul_le_mul_right _ c

end
end Curve

/-! ## Nearby -/

namespace Curve
open MvPolynomial Finset
noncomputable section

def nearby (S : Finset Site) (x : Site) (H : ℕ) :=
  S.filter fun y => y ≠ x ∧ height x y ≤ H

def factor (d t : ℕ) := d^2 + fee (t+1+complexity d t) * (d*(d*(t+2+1)))

variable {h t d H : ℕ} {F : RF} {x : Site} {S : Finset Site}

/-- Uniform bound for a smooth anchor with an arbitrary rational equation. -/
theorem nearby_card (a : Setup h t d F S) (hx : x ∈ S) (sm : Smooth F (rat x)) (hH : 1 ≤ H) :
    (nearby S x H).card ≤ factor d t * h * H := by
  obtain ⟨hh,hd,hw,_⟩ := a.le
  obtain ⟨P,l,z,deg,bd,few⟩ := model hh hd hw a.ir a.deg S ⟨x,hx⟩ a.box a.zero
  let A := nearby S x H
  let e (y : Site) := eval y (pderiv l P) = 0
  let T := A.filter fun y => ¬e y
  have asub : A ⊆ S := filter_subset _ _
  have sub : T ⊆ S := (filter_subset _ _).trans asub
  have ne : ∀ y ∈ T, y ≠ x := fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).2.1
  have small : ∀ y ∈ T, height x y ≤ H :=
    fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).2.2
  have pos (y : Site) (hy : y ∈ T) : 0 < badFactor x P l y :=
    Nat.mul_pos (common_pos (ne y hy)) (Int.natAbs_pos.mpr (mem_filter.mp hy).2)
  have b (y : Site) (hy : y ∈ T) : badFactor x P l y ≤ h^(t+1+complexity d t) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((common_le (ne y hy)).trans (span_le hh (a.box x hx) (a.box y (sub hy))))
      (bd y (sub hy))
  have g (p : ℕ) (hp : p.Prime) (large : h*H < p) :
      (T.filter fun y => ¬p ∣ badFactor x P l y).card ≤ p*(d*(d*(t+2+1))) := by
    apply good_at_prime a hx sm z deg hH hp large.le (l:=l)
    · exact (filter_subset _ _).trans sub
    · exact fun y hy => ne y (mem_filter.mp hy).1
    · exact fun y hy => small y (mem_filter.mp hy).1
    · exact fun _ hy => (mem_filter.mp hy).2
  have u := avoid _ hh (Nat.le_mul_of_pos_right h hH) T _ pos b g
  have v : (A.filter e).card ≤ d^2 :=
    (card_le_card (filter_subset_filter _ asub)).trans few
  have eq : (A.filter e).card + T.card = A.card := filter_card_add_filter_neg_card_eq_card e
  change A.card ≤ _
  rw [← eq,factor,add_mul,add_mul]
  apply Nat.add_le_add
  · exact v.trans ((Nat.le_mul_of_pos_right _ (by omega : 0<h)).trans
      (Nat.le_mul_of_pos_right _ hH))
  · exact u.trans (by ring_nf; exact le_rfl)

end
end Curve

/-! ## Energy -/

namespace Curve
open MvPolynomial Finset
noncomputable section

def weight (x y : Site) : ℝ := (height x y : ℝ)⁻¹

def row (S : Finset Site) (x : Site) : ℝ := ∑ y ∈ S, weight x y

/-- Each unordered pair contributes once. The diagonal has zero weight. -/
def energy (S : Finset Site) : ℝ := (∑ x ∈ S, row S x) / 2

lemma weight_symm (x y : Site) : weight x y = weight y x := by
  unfold weight; rw [height_symm]

@[simp] lemma weight_self (x : Site) : weight x x = 0 := by simp [weight]

lemma weight_le (x y : Site) : weight x y ≤ 1 := by
  by_cases h : y=x
  · simp [h]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast height_pos h : (1:ℝ) ≤ height x y)

lemma row_le (S : Finset Site) (x : Site) : row S x ≤ S.card := by
  exact (sum_le_sum (s:=S) (fun y _ => weight_le x y)).trans (by simp)

variable {h t d : ℕ} {F : RF} {x : Site} {S : Finset Site}

lemma shell_cost (a : Setup h t d F S) (hx : x ∈ S) (sm : Smooth F (rat x)) (r : ℕ) :
    (∑ y ∈ nearby S x (h^(r+1)) \ nearby S x (h^r), weight x y) ≤
      (factor d t : ℝ) * h^2 := by
  let A := nearby S x (h^(r+1))
  let B := nearby S x (h^r)
  have hp := a.le.1
  have h0 : 0 < h := by omega
  have hr : (0:ℝ) < (h:ℝ)^r := by positivity
  have c : ((A \ B).card:ℝ) ≤ (factor d t:ℝ)*h*(h:ℝ)^(r+1) := by
    exact_mod_cast (card_le_card (sdiff_subset : A \ B ⊆ A)).trans
      (nearby_card a hx sm (one_le_pow₀ (by omega : 1 ≤ h)))
  calc
    _ ≤ ∑ _y ∈ A \ B, ((h:ℝ)^r)⁻¹ := by
      apply sum_le_sum
      intro y hy
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
      obtain ⟨g,ne,_⟩ := mem_filter.mp ha
      have b : h^r < height x y := lt_of_not_ge (fun e => hb (mem_filter.mpr ⟨g,ne,e⟩))
      exact inv_anti₀ hr (by exact_mod_cast b.le : (h:ℝ)^r ≤ height x y)
    _ = ((A \ B).card:ℝ) * ((h:ℝ)^r)⁻¹ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (factor d t:ℝ)*h*(h:ℝ)^(r+1)*((h:ℝ)^r)⁻¹ :=
      mul_le_mul_of_nonneg_right c (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

lemma cumulative_cost (a : Setup h t d F S) (hx : x ∈ S) (sm : Smooth F (rat x)) (r : ℕ) :
    (∑ y ∈ nearby S x (h^r), weight x y) ≤ ((r:ℝ)+1)*((factor d t:ℝ)*h^2) := by
  have h1 : 1 ≤ h := by have := a.le.1; omega
  induction r with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_add,one_mul]
    apply (row_le _ x).trans
    have b := nearby_card a hx sm (le_refl 1)
    exact_mod_cast (b.trans (by
      rw [mul_one,sq,← mul_assoc]
      exact Nat.le_mul_of_pos_right _ h1 : factor d t*h*1 ≤ factor d t*h^2))
  | succ r ih =>
    have sub : nearby S x (h^r) ⊆ nearby S x (h^(r+1)) := by
      intro y hy
      obtain ⟨g,e,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨g,e,b.trans (Nat.pow_le_pow_right h1 (by omega))⟩
    rw [← sum_sdiff sub,Nat.cast_succ]
    exact (add_le_add (shell_cost a hx sm r) ih).trans (by ring_nf; exact le_rfl)

lemma smooth_cost (a : Setup h t d F S) (hx : x ∈ S) (sm : Smooth F (rat x)) :
    row S x ≤ (↑(t+2:ℕ):ℝ) * ((factor d t:ℝ)*h^2) := by
  have e : (∑ y ∈ nearby S x (h^(t+1)), weight x y) = row S x := by
    apply sum_subset (filter_subset _ _)
    intro y hy g
    by_cases b : y=x
    · rw [b,weight_self]
    exact False.elim (g (mem_filter.mpr ⟨hy,b,height_le a.le.1 (a.box x hx) (a.box y hy)⟩))
  rw [← e]
  convert cumulative_cost a hx sm (t+1) using 1
  push_cast
  ring

end
end Curve

/-! ## Finite -/

namespace Curve
open MvPolynomial Finset
noncomputable section

def multiplier (d t : ℕ) := d^2+(t+2)*factor d t

variable {h t d : ℕ} {F : RF} {S : Finset Site}

/-- Finite bound, uniform in the equation and independent of the population. -/
theorem box_energy (a : Setup h t d F S) :
    energy S ≤ (S.card:ℝ)*(multiplier d t:ℝ)*h^2 := by
  classical
  let L := S.filter fun x => Smooth F (rat x)
  let T := S.filter fun x => ¬Smooth F (rat x)
  have c : T.card ≤ d^2 := by
    rw [← a.deg]
    exact singular_bound a.ir (by rw [a.deg]; have := a.large; omega) S a.zero
  have u : (∑ x ∈ T, row S x) ≤ (d:ℝ)^2*S.card := by
    apply (sum_le_sum (fun x _ => row_le S x)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
  have b : (∑ x ∈ L, row S x) ≤ (S.card:ℝ)*((↑(t+2:ℕ):ℝ)*((factor d t:ℝ)*h^2)) := by
    apply (sum_le_sum (fun x hx => smooth_cost a (mem_filter.mp hx).1 (mem_filter.mp hx).2)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
  have e : (∑ x ∈ L, row S x) + (∑ x ∈ T, row S x) = ∑ x ∈ S, row S x :=
    sum_filter_add_sum_filter_not S (fun x => Smooth F (rat x)) _
  have hh : 1 ≤ (h:ℝ)^2 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ h by have := a.le.1; omega))
  have v := u.trans (le_mul_of_one_le_right (by positivity) hh)
  have g : (∑ x ∈ S, row S x) ≤ (S.card:ℝ)*(multiplier d t:ℝ)*h^2 := by
    rw [← e,multiplier]
    apply (add_le_add b v).trans
    push_cast
    ring_nf
    exact le_rfl
  unfold energy
  linarith only [g,show (0:ℝ) ≤ (S.card:ℝ)*(multiplier d t:ℝ)*h^2 by positivity]

def sufficient (d t : ℕ) := threshold d t + multiplier d t

theorem finite_energy (hh : sufficient d t ≤ h) (ir : Irreducible F)
    (large : 3 ≤ d) (deg : F.totalDegree = d) (box : ∀ y ∈ S, InBox h t y)
    (zero : ∀ y ∈ S, eval (rat y) F = 0) :
    energy S ≤ (S.card:ℝ)*(h:ℝ)^3 := by
  unfold sufficient at hh
  have a : Setup h t d F S := ⟨by omega,ir,large,deg,box,zero⟩
  apply (box_energy a).trans
  rw [mul_assoc,pow_succ' (h:ℝ) 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show multiplier d t ≤ h by omega)) (sq_nonneg _)) (by positivity)

end
end Curve
