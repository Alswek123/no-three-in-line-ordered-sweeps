import GridConics
import Mathlib.Data.Nat.Find

/-! ## Growth -/

namespace Fifths
namespace Growth

def Lin (f : ℕ → ℕ) := ∃ c : ℕ, ∀ m : ℕ, 1 ≤ m → f m ≤ c*m
def Mild (f : ℕ → ℕ) := ∃ c : ℕ, ∀ m : ℕ, 1 ≤ m → f m ≤ 2^(c*m^2)

variable {f g : ℕ → ℕ}

lemma Lin.const (a : ℕ) : Lin (fun _ => a) := ⟨a,fun _ p => Nat.le_mul_of_pos_right _ p⟩

lemma Lin.id : Lin (fun m => m) := ⟨1,fun _ _ => by simp⟩

lemma Lin.add (a : Lin f) (b : Lin g) : Lin (fun m => f m + g m) := by
  obtain ⟨c,e⟩ := a
  obtain ⟨d,k⟩ := b
  exact ⟨c+d,fun m p => (Nat.add_le_add (e m p) (k m p)).trans_eq (by rw [add_mul])⟩

lemma Lin.mul (a : Lin f) (d : ℕ) : Lin (fun m => d * f m) := by
  obtain ⟨c,e⟩ := a
  exact ⟨d*c,fun m p => (Nat.mul_le_mul_left d (e m p)).trans_eq (mul_assoc ..).symm⟩

lemma Lin.mul' (a : Lin f) (d : ℕ) : Lin (fun m => f m * d) := by
  simpa only [mul_comm d] using a.mul d

lemma Lin.kernel (n : ℕ) (a : Lin f) : Lin (fun m => Curve.cost n (f m)) := by
  induction n generalizing f with
  | zero => exact Lin.const _
  | succ n ih => exact ((Lin.const 1).add a).add (ih ((Lin.const 1).add (a.mul 2)))

lemma Lin.complexity (d : ℕ) (a : Lin f) : Lin (fun m => Curve.complexity d (f m)) :=
  (Lin.const 1).add ((((a.mul' d).kernel (Curve.width d)).add (Lin.const 1)).add (a.mul' d))

lemma Mild.mul (a : Mild f) (b : Mild g) : Mild (fun m => f m * g m) := by
  obtain ⟨c,e⟩ := a
  obtain ⟨d,k⟩ := b
  exact ⟨c+d,fun m p => (Nat.mul_le_mul (e m p) (k m p)).trans_eq (by rw [add_mul,pow_add])⟩

lemma Mild.add (a : Mild f) (b : Mild g) : Mild (fun m => f m + g m) := by
  obtain ⟨c,e⟩ := a
  obtain ⟨d,k⟩ := b
  refine ⟨c+d+1,fun m p => ?_⟩
  have y := (e m p).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    (Nat.mul_le_mul_right (m^2) (Nat.le_add_right c d)))
  have z := (k m p).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    (Nat.mul_le_mul_right (m^2) (Nat.le_add_left d c)))
  apply (Nat.add_le_add y z).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by rw [add_mul (c+d) 1,one_mul]; have := Nat.one_le_pow 2 m p; omega)

lemma Lin.exp (a : Lin f) : Mild (fun m => 2^f m) := by
  obtain ⟨c,e⟩ := a
  exact ⟨c,fun m p => Nat.pow_le_pow_right (by decide)
    ((e m p).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))⟩

lemma Lin.mild (a : Lin f) : Mild f := by
  obtain ⟨c,e⟩ := a.exp
  exact ⟨c,fun m p => (Nat.lt_two_pow_self).le.trans (e m p)⟩

lemma Lin.fact (a : Lin f) : Mild (fun m => (f m).factorial) := by
  obtain ⟨c,e⟩ := a
  refine ⟨c^2,fun m p => ?_⟩
  apply (Nat.factorial_le_pow _).trans
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : f m ≤ 2^f m) _).trans
  rw [← pow_mul,← sq,← mul_pow]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (e m p) 2)

lemma fee_bound (n : ℕ) : Curve.fee n + 2 = 2^(n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Curve.fee,show n+1+2 = n+2+1 by omega,pow_succ,← ih]
    omega

lemma Lin.fee (a : Lin f) : Mild (fun m => Curve.fee (f m)) := by
  obtain ⟨c,e⟩ := (a.add (Lin.const 2)).exp
  exact ⟨c,fun m p => (Nat.le_add_right ..).trans ((fee_bound _).le.trans (e m p))⟩

end Growth
end Fifths

/-! ## Base -/

namespace Fifths
open Growth Finset

def base (m : ℕ) : ℕ := 2^(4^m)
def bits (m D : ℕ) := D*m*4^m

lemma base_two (m : ℕ) : 2 ≤ base m :=
  Nat.le_self_pow (by positivity) _

lemma sq_bound {m : ℕ} (u : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, u using Nat.le_induction with
  | base => decide
  | succ m h ih => rw [pow_succ 2]; nlinarith

lemma mild_bound {f : ℕ → ℕ} (b : Mild f) :
    ∃ c : ℕ, ∀ m ≥ c, f m ≤ base m := by
  obtain ⟨c,h⟩ := b
  refine ⟨c+4,fun m p => (h m (by omega)).trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  rw [show 4 = 2*2 from rfl,mul_pow]
  exact Nat.mul_le_mul ((show c ≤ m by omega).trans Nat.lt_two_pow_self.le)
    (sq_bound (by omega))

lemma sufficient_mild (d : ℕ) : Mild (fun m => Curve.sufficient d (8*m)) := by
  have l := Growth.Lin.id.mul 8
  have g := (l.add (Growth.Lin.const 2)).add (Growth.Lin.const 1)
  have u := ((l.add (Growth.Lin.const 1)).add (l.complexity d)).fee
  have a := (Growth.Lin.const (2+d+Curve.width d)).mild.add (g.mul 2).fact
  have b := (Growth.Lin.const (d^2)).mild
  exact a.add (b.add ((l.add (Growth.Lin.const 2)).mild.mul (b.add (u.mul ((g.mul d).mul d).mild))))

lemma uniform_sufficient (J : ℕ) :
    ∃ K : ℕ, ∀ m ≥ K, ∀ d ≤ J, Curve.sufficient d (8*m) ≤ base m := by
  choose c h using fun d => mild_bound (sufficient_mild d)
  exact ⟨(range (J+1)).sup c, fun m u d b => h d m
    ((le_sup (f:=c) (mem_range.mpr (Nat.lt_succ_of_le b))).trans u)⟩

lemma bits_small {m D : ℕ} (p : 4 ≤ m) (q : D ≤ m) :
    bits m D + 1 ≤ 2^(4*m) := by
  have t : bits m D ≤ 2^(3*m) := by
    unfold bits
    rw [show 3*m=m+2*m by ring,pow_add,pow_mul,show 2^2=4 from rfl]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right m q).trans (by rw [← sq]; exact sq_bound p))
  have v : 1 ≤ 2^(3*m) := Nat.one_le_pow _ _ (by decide)
  have j : 2^(3*m+1) ≤ 2^(4*m) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at j
  omega

lemma bits_base {m D : ℕ} (p : 4 ≤ m) (q : D ≤ m) :
    bits m D + 1 ≤ base m := by
  apply (bits_small p q).trans
  have g := sq_bound p
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by nlinarith : 4*m ≤ 2^m) (Nat.pow_le_pow_left (by decide) _)

lemma base_bits (m D : ℕ) : base m ^ (D*m) = 2^bits m D := by
  rw [base,← pow_mul,bits,mul_comm]

end Fifths

/-! ## Over -/

namespace Fifths
open Finset Real
noncomputable section

variable {m N D : ℕ}

lemma prime_cut (p : 0 < m) : 1 < 2^m :=
  lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_self_pow p.ne' _)

lemma over_small (p : 4 ≤ m) (q : D ≤ m) (n : 1 ≤ N)
    (u : N ≤ 2^bits m D) :
    overhead N (2^m) (bits m D) ≤ (base m:ℝ)^(20*D+4) := by
  have a : 0 < log (↑(2^m:ℕ):ℝ) := log_pos (by exact_mod_cast prime_cut (by omega : 0<m))
  have t : log N ≤ log (↑(2^bits m D:ℕ):ℝ) :=
    log_le_log (by positivity) (Nat.cast_le.mpr u)
  have c : exp (capExp N (2^m)) ≤ (base m:ℝ)^(20*D) := by
    have k : 0 < base m := lt_of_lt_of_le (by decide) (base_two m)
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,capExp,div_le_iff₀ a]
    apply (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 10)).trans
    rw [log_pow,base,bits]
    push_cast
    rw [log_pow,log_pow,log_pow]
    push_cast
    have l : (1:ℝ) ≤ 2 * log 2 := by linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    have y : 0 ≤ log 2 := by linarith
    linarith only [mul_le_mul_of_nonneg_left l
      (show 0 ≤ (D:ℝ)*m*log 2*4^m by positivity)]
  have e : ((bits m D:ℝ)+1)^(2^m:ℕ) ≤ (base m:ℝ)^4 := by
    have v : (bits m D+1)^(2^m:ℕ) ≤ base m ^4 := by
      apply (Nat.pow_le_pow_left (bits_small p q) _).trans
      rw [base,← pow_mul,← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [mul_assoc,mul_comm (4^m),show 4^m = 2^m*2^m by rw [← mul_pow]; rfl]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
    exact_mod_cast v
  rw [pow_add,overhead]
  exact mul_le_mul c e (by positivity) (by positivity)

lemma tau_of_scale (p : 4 ≤ m) (q : D ≤ m) (n : 1 ≤ N)
    {B : ℕ} (u : N^B ≤ 2^bits m D) : Tau N B (base m^(20*D+4)) := by
  intro d hd b
  have a := divisor_sieve u (prime_cut (by omega : 0<m)) hd b
  exact_mod_cast a.trans (over_small p q (Nat.one_le_pow _ _ n) u)

end
end Fifths

/-! ## Cond -/

namespace Fifths
open Finset Real
noncomputable section

def budgetD (J : ℕ) := 8 + 8*conicExp + 8*(range (J+1)).sup valueExp
def lossExp (J A : ℕ) := 20*budgetD J + 4 + (A+1) + 5

variable {J m N R A D : ℕ}

lemma widen (u : N ≤ base m^(8*m)) {B : ℕ} (b : 8*B ≤ D) :
    N^B ≤ 2^bits m D := by
  rw [← base_bits]
  apply (Nat.pow_le_pow_left u _).trans
  rw [← pow_mul,mul_right_comm]
  exact Nat.pow_le_pow_right (le_trans (by decide) (base_two _)) (Nat.mul_le_mul_right _ b)

lemma nat_loss (p : 4 ≤ m) (q : budgetD J ≤ m) (n : 2 ≤ N)
    (u : N ≤ base m^(8*m)) (r : 1 ≤ R) (A : ℕ) :
    Scale N R (base m^lossExp J A) (base m^(A+1)*R^2) := by
  let D := budgetD J
  let K := 20*D+4
  let L := base m^lossExp J A
  have h := base_two m
  have e : 8 ≤ D := by unfold D budgetD; omega
  have v : N ≤ 2^bits m D := by simpa using (widen (B:=1) u (by simpa using e))
  have b : 1 ≤ base m := by omega
  have k := over_small p q (show 1 ≤ N by omega) v
  have g : 32 * base m^K * base m^(A+1) ≤ L := by
    unfold L lossExp
    rw [pow_add _ _ 5,pow_add _ _ (A+1)]
    have f := Nat.pow_le_pow_left h 5
    change 2^5 * base m^K * base m^(A+1) ≤ base m^K * base m^(A+1) * base m^5
    rw [mul_assoc,mul_comm (2^5)]
    exact Nat.mul_le_mul_left _ f
  have j : base m^K ≤ L := (Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ b)).trans g)
  refine ⟨by omega,r,Nat.one_le_pow _ _ b,
    Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ b),2^m,bits m D,
    prime_cut (by omega),v,k.trans (by exact_mod_cast j),?_⟩
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k
    (by norm_num : (0:ℝ) ≤ 24)) (Nat.cast_nonneg _)).trans
  have x : 24 * base m ^ K * (base m ^ (A+1) * R^2) ≤ L^2 * R^2 := by
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 24 ≤ 32 by decide))).trans
      (g.trans (Nat.le_self_pow (by decide) _))
  exact_mod_cast x

end
end Fifths

/-! ## Ready -/

namespace Fifths
open Finset

variable {J m N R : ℕ}

lemma scale_ready (p : 4 ≤ m) (q : budgetD J ≤ m) (n : 2 ≤ N)
    (u : N ≤ base m^(8*m)) (r : 2 ≤ R) (j : J ≤ R^2)
    (w : ∀ d ≤ J, Curve.width d ≤ N)
    (s : ∀ d ≤ J, Curve.sufficient d (8*m) ≤ base m) (A : ℕ) :
    Conditions N R (base m^lossExp J A) (base m^(A+1)*R^2) J := by
  let D := budgetD J
  have e : 1 ≤ base m := le_trans (by decide) (base_two _)
  have a := nat_loss p q n u (show 1 ≤ R by omega) A
  refine ⟨a,n,le_trans ((by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left r _)) a.rad_le,
    j.trans a.rad_le,w,?_,?_,?_⟩
  · intro d hd
    have t := le_sup (s:=range (J+1)) (f:=valueExp) (mem_range.mpr (Nat.lt_succ_of_le hd))
    have b : 8 * valueExp d ≤ D := by unfold D budgetD; omega
    have v := tau_of_scale p q (by omega : 1 ≤ N) (widen u b)
    exact fun x hx hy => (v x hx hy).trans (Nat.pow_le_pow_right e (by unfold lossExp; omega))
  · have b : 8*conicExp ≤ D := by unfold D budgetD; omega
    refine ⟨_,tau_of_scale p q (by omega : 1 ≤ N) (widen u b),?_⟩
    have g : 12 ≤ base m^5 := le_trans (by decide : 12 ≤ 2^5) (Nat.pow_le_pow_left (base_two _) _)
    apply (Nat.mul_le_mul_right _ g).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right e (by unfold lossExp; omega)
  · intro d hd
    refine ⟨base m,8*m,u,s d hd,?_⟩
    apply (Nat.mul_le_mul_right _ (base_two m)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right e (by unfold lossExp; omega)

end Fifths

/-! ## Count -/

namespace Fifths
open Finset Real
noncomputable section
variable {N m : ℕ}

lemma log_base_le (p : 8 ≤ m) (n : 1 ≤ N) (u : N ≤ base m^(8*m)) : log N ≤ base m := by
  rw [base_bits] at u
  have t := log_le_log (by positivity : (0:ℝ) < N) (Nat.cast_le (α:=ℝ) |>.mpr u)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at t
  have a : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact t.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) a).trans
    (Nat.cast_le.mpr ((Nat.le_succ _).trans (bits_base (by omega) p))))

end
end Fifths

/-! ## Window -/

namespace Fifths
open Finset Real
noncomputable section

def Window (N m : ℕ) := base m^m ≤ N ∧ N ≤ base m^(8*m)

lemma windows {N b : ℕ} (a : 1 ≤ b) (w : base b^b ≤ N) :
    ∃ m ≥ b, Window N m := by
  let P (m : ℕ) := base m^m ≤ N
  have e (m : ℕ) : m ≤ base m^m :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (base_two _) _)
  let m := Nat.findGreatest P N
  have j : b ≤ m := Nat.le_findGreatest ((e b).trans w) w
  have v : P m := Nat.findGreatest_spec ((e b).trans w) w
  have g : N < base (m+1)^(m+1) := lt_of_not_ge fun h =>
    Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self m) ((e _).trans h) h
  refine ⟨m,j,v,g.le.trans ?_⟩
  rw [base,base,← pow_mul,← pow_mul,pow_succ 4,mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

variable {N m R K : ℕ}

lemma Window.lower (w : Window N m) (p : 1 ≤ m) :
    m ≤ base m ∧ base m ≤ N := by
  refine ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) ?_),
    (Nat.le_self_pow (by omega) _).trans w.1⟩
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)

lemma Window.bits_le (w : Window N m) (p : 8 ≤ m) :
    N ≤ 2^(bits m 8) ∧ bits m 8 + 1 ≤ base m := by
  have v := w.2
  rw [base_bits] at v
  exact ⟨v,bits_base (by omega) p⟩

def rate (N : ℕ) := log N / log (log N)

lemma Window.rate_bound (w : Window N m) (p : 8 ≤ m) :
    log (base m) ≤ 4 * rate N := by
  obtain ⟨a,b⟩ := w.lower (by omega)
  have u : 8 ≤ N := (p.trans a).trans b
  have c : (1:ℝ) < log N := by
    have i : (↑(2^3:ℕ):ℝ) ≤ N := by exact_mod_cast u
    have j := log_le_log (by positivity) i
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at j
    norm_num at j
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have y : log (log N) ≤ (4:ℝ)*m := by
    have z := w.bits_le p
    have e := log_le_log (by positivity : (0:ℝ) < N) (Nat.cast_le.mpr z.1)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at e
    have k : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have f : log N ≤ (↑(2^(4*m):ℕ):ℝ) :=
      e.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) k).trans
        (Nat.cast_le.mpr ((Nat.le_succ _).trans (bits_small (by omega) p))))
    apply (log_le_log (by linarith) f).trans
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    push_cast
    exact mul_le_of_le_one_right (by positivity) k
  have bh : 0 < base m := by omega
  have v := log_le_log (show 0 < (↑(base m^m:ℕ):ℝ) by positivity) (Nat.cast_le.mpr w.1)
  rw [Nat.cast_pow,log_pow] at v
  rw [rate,← mul_div_assoc,le_div_iff₀ (log_pos c)]
  apply (mul_le_mul_of_nonneg_left y (log_nn (by omega : 0 < base m))).trans
  linarith only [v]

end
end Fifths

/-! ## Resolve -/

namespace Fifths
open Finset Real
noncomputable section

variable {S : Finset Site} {N m R K A B : ℕ}

lemma fourth {k : ℕ} (p : 0 < k) : ∃ R : ℕ, k ≤ R^4 ∧ R^4 ≤ 16*k := by
  have b : ∃ r : ℕ, k ≤ r^4 := ⟨k,Nat.le_self_pow (by decide) _⟩
  let r := Nat.find b
  have c : k ≤ r^4 := Nat.find_spec b
  have t : r ≠ 0 := fun e => (not_le.mpr p) (by simpa [e] using c)
  obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero t
  rw [h] at c
  refine ⟨j+1,c,?_⟩
  by_cases y : j=0
  · subst j; simp; omega
  have d : j^4 < k := lt_of_not_ge (Nat.find_min b (show j < r by omega))
  exact (Nat.pow_le_pow_left (by omega : j+1 ≤ 2*j) 4).trans (by
    rw [mul_pow]; exact Nat.mul_le_mul_left _ d.le)

def loss (A B : ℕ) := lossExp (2*B) A

lemma coarse_power (n : 4 ≤ N) (a : MaxCap N S) (b : S.card ≤ R^4) :
    N ≤ R^10 := by
  have h := coarse a (by omega)
  have z : 2 ≤ R := by
    by_contra! t
    have g := b.trans (Nat.pow_le_pow_left (Nat.le_of_lt_succ t) 4)
    have v := Nat.pow_le_pow_left g 2
    omega
  have c : S.card ≤ R^8 := b.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have d : S.card^2 ≤ R^8 := by simpa only [← pow_mul] using Nat.pow_le_pow_left b 2
  exact h.trans ((show S.card + 2*S.card^2 ≤ R^8*3 by omega).trans (by
    rw [show 10 = 8+2 from rfl,pow_add]
    exact Nat.mul_le_mul_left _ (le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left z _))))

end
end Fifths

/-! ## Sharp -/

namespace Fifths
open Finset Real
noncomputable section

def gridExp (A : ℕ) := 4*(2*loss A 10+15) + 20

variable {S : Finset Site} {N m R L A : ℕ}

lemma grid_absorb (b : S.card ≤ R^4) (a : MaxCap N S)
    (p : 8 ≤ m) (w : Window N m)
    (sc : Conditions N R (base m^L) (base m^(A+1)*R^2) 20)
    (pc : PointCount N R (base m^(A+1)*R^2) 20) :
    N ≤ base m^(2*L+15)*R^5 := by
  obtain ⟨v,e⟩ := w.bits_le p
  have c := finite_grid sc pc b a v
  have f : S.card ≤ R^5 := b.trans (Nat.pow_le_pow_right sc.rad_pos (by decide))
  let H := base m
  have x : 1 ≤ H := le_trans (by decide) (base_two _)
  have g : 9289 ≤ H^14 := le_trans (by decide : 9289 ≤ 2^14) (Nat.pow_le_pow_left (base_two m) _)
  have y : 1 ≤ (H^L)^2*H := Nat.mul_pos (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ x)) x
  apply c.trans
  calc
    _ ≤ 9289 * ((H^L)^2 * H) * R^5 := by
      have j := Nat.mul_le_mul_left (9288 * (H^L)^2 * R^5) e
      have k := Nat.mul_le_mul_right (R^5) y
      change S.card + 9288*(H^L)^2*R^5*(bits m 8+1) ≤ _
      change _ ≤ 9288 * (H^L)^2 * R^5 * H at j
      linarith only [f,j,k]
    _ ≤ H^14 * ((H^L)^2 * H) * R^5 := by gcongr
    _ = _ := by unfold H; ring

end
end Fifths

/-! ## Main -/

namespace Fifths
open Finset Real
noncomputable section

lemma to_rate {N m k E : ℕ} (p : 8 ≤ m) (w : Window N m)
    (a : N^4 ≤ base m^E * k^5) :
    (N:ℝ)^((4:ℝ)/5) * exp (-(4*(E:ℝ)/5) * rate N) ≤ k := by
  obtain ⟨b,h⟩ := w.lower (by omega)
  have n : 0 < N := by omega
  have y : 0 < k := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,zero_pow (by decide : 5 ≠ 0),mul_zero] at a
    exact (not_le.mpr (pow_pos n 4)) a
  have s : 0 < base m := by omega
  have l := log_le_log (show 0 < (↑(N^4:ℕ):ℝ) by positivity) (Nat.cast_le.mpr a)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at l
  push_cast at l
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_exp]
  linarith only [l,mul_le_mul_of_nonneg_left (w.rate_bound p) (Nat.cast_nonneg (α:=ℝ) E)]

def minMax (N : ℕ) := sInf {k : ℕ | ∃ S, MaxCap N S ∧ S.card = k}

lemma minMax_attained (N : ℕ) : ∃ S, MaxCap N S ∧ S.card = minMax N := by
  classical
  let V := (board N).powerset.filter Cap
  have u : V.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun x hx => by simp at hx⟩⟩
  obtain ⟨S,s,b⟩ := exists_max_image V card u
  obtain ⟨a,c⟩ := mem_filter.mp s
  have h : MaxCap N S := by
    refine ⟨mem_powerset.mp a,c,fun T t v g => ?_⟩
    have e := b T (mem_filter.mpr ⟨mem_powerset.mpr t,g⟩)
    exact (eq_of_subset_of_card_le v e).ge
  exact Nat.sInf_mem (s:={k | ∃ S, MaxCap N S ∧ S.card = k}) ⟨_,S,h,rfl⟩

end
end Fifths
