import GridWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic

/-! ## Log -/

namespace Fifths
open Finset Real
noncomputable section

def primesTo (N : ℕ) := (range (N+1)).filter Nat.Prime

variable {p n N : ℕ}

@[simp] lemma mem_primesTo : p ∈ primesTo N ↔ p ≤ N ∧ p.Prime := by
  simp [primesTo,Nat.lt_succ_iff]

lemma log_nn (h : 0 < n) : 0 ≤ log n := log_nonneg (by exact_mod_cast h)

lemma log_factor (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, log p * (n.factorization p : ℝ)) = log n := by
  have e : (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) = n := by
    simpa only [Finsupp.prod,Nat.cast_prod,Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : ℝ)) (Nat.factorization_prod_pow_eq_self hn)
  refine Eq.trans ?_ (congrArg log e)
  rw [log_prod _ _ (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (Nat.mem_primeFactors.mp hp).1.ne_zero))]
  exact sum_congr rfl fun p _ => by rw [log_pow,mul_comm]

lemma log_factor_to (hn : n ≠ 0) (h : n ≤ N) :
    (∑ p ∈ primesTo N, log p * (n.factorization p : ℝ)) = log n := by
  have s : n.primeFactors ⊆ primesTo N := by
    intro p hp
    obtain ⟨a,b,c⟩ := Nat.mem_primeFactors.mp hp
    exact mem_primesTo.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero c) b).trans h,a⟩
  rw [← log_factor hn]
  exact (sum_subset s (fun p _ hp => by
    have v : p ∉ n.factorization.support := hp
    simp [not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr v)])).symm

lemma log_weight_dvd (hn : n ≠ 0) (u : ℕ → ℕ)
    (h : ∀ p ∈ primesTo N, p ^ u p ∣ n) :
    (∑ p ∈ primesTo N, log p * (u p : ℝ)) ≤ log n := by
  rw [← log_factor_to hn (le_max_left n N)]
  have t : primesTo N ⊆ primesTo (max n N) := by
    simp only [subset_iff,mem_primesTo]
    exact fun _ a => ⟨a.1.trans (le_max_right ..),a.2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg t (fun p hp _ =>
    mul_nonneg (log_nn (mem_primesTo.mp hp).2.pos) (Nat.cast_nonneg _)))
  apply sum_le_sum
  intro p hp
  have q := (mem_primesTo.mp hp).2
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    ((q.pow_dvd_iff_le_factorization hn).mp (h p hp))) (log_nn q.pos)

structure Budget (N : ℕ) (T : ℕ → ℕ) : Prop where
  mono : ∀ d p : ℕ, 0 < d → 0 < p → T (d*p) ≤ T d
  prime : ∀ d : ℕ, 0 < d →
    ∑ p ∈ primesTo N, log p * (T (d*p) : ℝ) ≤ 9 * log N * T d

end
end Fifths

/-! ## Budget -/

namespace Fifths
open Finset Real
noncomputable section

variable {N n : ℕ} {S : Finset Site}

lemma Full.all {I : Type} [Fintype I] [DecidableEq I] {z : I → Site}
    (h : Full z 1) (d : ℕ) : Full z d := by
  simpa only [one_mul] using (refine_weight h Nat.one_pos d).1

lemma site_budget (hn : 1 ≤ N) (s : S ⊆ board N) (h : Full (sites S) 1) :
    Budget N (weight (sites S)) where
  mono d p hd _ := (refine_weight (h.all d) hd p).2
  prime d hd := by
    obtain ⟨a,ha,e⟩ := (h.all d).min
    have b : Fintype.card S ≤ N^2 := by
      simpa using card_le_card s
    have u := det_size hd hn (fun i => s i.property) b ha
    have m := Int.natAbs_pos.mpr ha
    have l := log_weight_dvd (N:=N) m.ne' (fun p => weight (sites S) (d*p))
      (fun p _ => Int.natCast_dvd.mp (by rw [Nat.cast_pow]; exact det_weight_dvd hd p a))
    apply l.trans
    apply (log_le_log (by positivity) (Nat.cast_le.mpr u)).trans
    rw [Nat.cast_pow,log_pow,e]
    push_cast
    exact le_of_eq (by ring)

def divides (n d : ℕ) := if d ∣ n then 1 else 0

lemma divisor_budget (hn : 0 < n) (b : n ≤ N) : Budget N (divides n) where
  mono d p _ _ := by
    unfold divides
    split
    next e => rw [if_pos ((dvd_mul_right d p).trans e)]
    next => exact Nat.zero_le _
  prime d _ := by
    by_cases e : d ∣ n
    · apply (log_weight_dvd hn.ne' (fun p => divides n (d*p)) (fun p _ => by
        dsimp only [divides]
        split
        next v => rw [pow_one]; exact (dvd_mul_left p d).trans v
        next => simp)).trans
      rw [divides,if_pos e,Nat.cast_one,mul_one]
      linarith only [log_le_log (by positivity) (Nat.cast_le.mpr b),log_nn (hn.trans_le b)]
    · have t (p : ℕ) : ¬ d*p ∣ n := fun u => e ((dvd_mul_right d p).trans u)
      simp [divides,e,t]

end
end Fifths

/-! ## Parent -/

namespace Fifths
open Finset Real
noncomputable section

variable {p d N : ℕ}

lemma mem_moduli : d ∈ moduli N ↔ 0 < d ∧ d ≤ N := mem_Icc

lemma transfer_one (q : p.Prime) (N : ℕ) (F : ℕ → ℝ) (h : ∀ d, 0 ≤ F d) :
    ∑ d ∈ moduli N, log p * (d.factorization p : ℝ) * F d ≤
      ∑ a ∈ moduli N, log p * ((a.factorization p:ℝ)+1) * F (a*p) := by
  let s := (moduli N).filter (fun d => p ∣ d)
  let u := (moduli N).image (fun a => a*p)
  have v : s ⊆ u := by
    intro d hd
    obtain ⟨e,t⟩ := mem_filter.mp hd
    obtain ⟨i,j⟩ := mem_moduli.mp e
    exact mem_image.mpr ⟨d/p,mem_moduli.mpr ⟨Nat.div_pos (Nat.le_of_dvd i t) q.pos,
      (Nat.div_le_self ..).trans j⟩,Nat.div_mul_cancel t⟩
  let f (d : ℕ) := log p * (d.factorization p:ℝ) * F d
  calc
    _ = ∑ d ∈ s, f d := by
      symm
      refine sum_subset (filter_subset ..) ?_
      intro d hd t
      have a : ¬ p ∣ d := fun w => t (mem_filter.mpr ⟨hd,w⟩)
      simp [f,Nat.factorization_eq_zero_of_not_dvd a]
    _ ≤ ∑ d ∈ u, f d := sum_le_sum_of_subset_of_nonneg v (fun d _ _ =>
      mul_nonneg (mul_nonneg (log_nn q.pos) (Nat.cast_nonneg _)) (h d))
    _ = _ := by
      unfold u
      rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right q.pos e)]
      refine sum_congr rfl fun a ha => ?_
      simp [f,Nat.factorization_mul (mem_moduli.mp ha).1.ne' q.ne_zero,q.factorization_self]

theorem transfer (N : ℕ) (F : ℕ → ℝ) (h : ∀ d, 0 ≤ F d) :
    ∑ d ∈ moduli N, log d * F d ≤
      ∑ a ∈ moduli N, ∑ p ∈ primesTo N, log p * ((a.factorization p:ℝ)+1) * F (a*p) := by
  have e (d : ℕ) (hd : d ∈ moduli N) :
      log d * F d = ∑ p ∈ primesTo N, log p * (d.factorization p:ℝ) * F d := by
    obtain ⟨l,u⟩ := mem_moduli.mp hd
    rw [← sum_mul,log_factor_to l.ne' u]
  rw [sum_congr rfl e,sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun p hp => transfer_one (mem_primesTo.mp hp).2 N F h

end
end Fifths

/-! ## Grade -/

namespace Fifths
open Finset Real
noncomputable section

def largePrimes (N P : ℕ) := (primesTo N).filter fun p => P ≤ p
def grade (N P d : ℕ) := ∑ p ∈ largePrimes N P, d.factorization p
def layer (N P j : ℕ) := (moduli N).filter fun d => grade N P d = j

variable {p d N P j : ℕ} {T : ℕ → ℕ}

lemma large_prime (h : p ∈ largePrimes N P) : p.Prime :=
  (mem_primesTo.mp (mem_filter.mp h).1).2

lemma grade_mul (a : 0 < d) (h : p ∈ largePrimes N P) :
    grade N P (d*p) = grade N P d + 1 := by
  have q := large_prime h
  unfold grade
  simp only [Nat.factorization_mul a.ne' q.ne_zero,Finsupp.add_apply,sum_add_distrib]
  rw [sum_eq_single_of_mem p h (f:=fun r => p.factorization r)]
  · rw [q.factorization_self]
  · intro r _ ne
    rw [q.factorization,Finsupp.single_eq_of_ne ne.symm]

lemma large_grade_bound (b : 1 < P) :
    log P * grade N P d ≤
      ∑ p ∈ largePrimes N P, log p * (d.factorization p:ℝ) := by
  rw [grade,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_right (log_le_log (by positivity)
      (Nat.cast_le.mpr (mem_filter.mp hp).2)) (Nat.cast_nonneg _)

lemma layer_mul (h : p ∈ largePrimes N P) (j : ℕ) (T : ℕ → ℕ) :
    ∑ d ∈ layer N P (j+1), log p * (d.factorization p:ℝ) * (T d:ℝ) ≤
      ∑ a ∈ layer N P j, log p * ((a.factorization p:ℝ)+1) * (T (a*p):ℝ) := by
  let F (d : ℕ) : ℝ := if grade N P d = j+1 then (T d:ℝ) else 0
  have t := transfer_one (large_prime h) N F (fun _ => by unfold F; split <;> positivity)
  unfold layer
  rw [sum_filter,sum_filter]
  refine le_trans (le_of_eq ?_) (t.trans (le_of_eq ?_))
  · exact sum_congr rfl fun d _ => by simp [F,mul_ite]
  · exact sum_congr rfl fun a ha => by
      simp [F,grade_mul (mem_moduli.mp ha).1 h,mul_ite]

lemma prime_total (t : Budget N T) (hd : d ∈ moduli N) (P : ℕ) :
    ∑ p ∈ largePrimes N P, log p * ((d.factorization p:ℝ)+1) * (T (d*p):ℝ)
      ≤ 10 * log N * T d := by
  obtain ⟨a,b⟩ := mem_moduli.mp hd
  calc
    _ ≤ ∑ p ∈ primesTo N, log p * ((d.factorization p:ℝ)+1) * (T (d*p):ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro p hp _
      have := log_nn (mem_primesTo.mp hp).2.pos
      positivity
    _ ≤ ∑ p ∈ primesTo N, (log p * (d.factorization p:ℝ) * T d + log p * (T (d*p):ℝ)) := by
      apply sum_le_sum
      intro p hp
      have q := (mem_primesTo.mp hp).2
      rw [mul_add,mul_one,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (t.mono d p a q.pos))
        (mul_nonneg (log_nn q.pos) (Nat.cast_nonneg _))) le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,log_factor_to a.ne' b]
      linarith only [t.prime d a,mul_le_mul_of_nonneg_right
        (log_le_log (by positivity) (Nat.cast_le.mpr b)) (Nat.cast_nonneg (α:=ℝ) (T d))]

end
end Fifths

/-! ## Layer -/

namespace Fifths
open Finset Real
noncomputable section

def total (N P : ℕ) (T : ℕ → ℕ) (j : ℕ) := ∑ d ∈ layer N P j, (T d : ℝ)

def capExp (N P : ℕ) := 10 * log N / log P

variable {P N j : ℕ} {T : ℕ → ℕ}

lemma total_nn (N P : ℕ) (T : ℕ → ℕ) (j : ℕ) : 0 ≤ total N P T j :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma layers_rec (b : 1 < P) (t : Budget N T) (j : ℕ) :
    ((j:ℝ)+1) * total N P T (j+1) ≤ capExp N P * total N P T j := by
  have v : 0 < log P := log_pos (by exact_mod_cast b)
  rw [capExp,div_mul_eq_mul_div,le_div_iff₀ v]
  calc
    _ = ∑ d ∈ layer N P (j+1), log P * (grade N P d:ℝ) * (T d:ℝ) := by
      unfold total
      rw [mul_sum,sum_mul]
      refine sum_congr rfl fun d hd => ?_
      rw [(mem_filter.mp hd).2,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ ∑ d ∈ layer N P (j+1), ∑ p ∈ largePrimes N P,
        log p * (d.factorization p:ℝ) * (T d:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (large_grade_bound b) (Nat.cast_nonneg _)
    _ ≤ ∑ d ∈ layer N P j, ∑ p ∈ largePrimes N P,
        log p * ((d.factorization p:ℝ)+1) * (T (d*p):ℝ) := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      exact sum_le_sum fun p hp => layer_mul hp j T
    _ ≤ _ := by
      unfold total
      rw [mul_sum]
      exact sum_le_sum fun d hd => prime_total t (mem_filter.mp hd).1 _

lemma layers_fact (n : 1 ≤ N) (b : 1 < P) (t : Budget N T) (j : ℕ) :
    total N P T j ≤ (capExp N P ^ j / j.factorial) * total N P T 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have u : 0 ≤ capExp N P :=
      div_nonneg (mul_nonneg (by norm_num) (log_nn n)) (log_nn (by omega))
    have a := (layers_rec b t j).trans (mul_le_mul_of_nonneg_left ih u)
    apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
    apply a.trans
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have h : (j:ℝ)+1 ≠ 0 := by positivity
    refine le_of_eq ?_
    rw [← mul_assoc ((j:ℝ)+1),← mul_div_assoc,mul_div_mul_left _ _ h]
    ring

lemma layers_sum (n : 1 ≤ N) (b : 1 < P) (t : Budget N T) :
    ∑ d ∈ moduli N, (T d:ℝ) ≤ exp (capExp N P) * total N P T 0 := by
  let m := (moduli N).sup (grade N P) + 1
  have e : ∑ j ∈ range m, total N P T j = ∑ d ∈ moduli N, (T d:ℝ) :=
    sum_fiberwise_of_maps_to (g:=grade N P) (fun d hd =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=grade N P) hd))) _
  rw [← e]
  apply (sum_le_sum (fun j _ => layers_fact n b t j)).trans
  rw [← sum_mul]
  have u : 0 ≤ capExp N P :=
    div_nonneg (mul_nonneg (by norm_num) (log_nn n)) (log_nn (by omega))
  exact mul_le_mul_of_nonneg_right (sum_le_exp_of_nonneg u _) (total_nn ..)

end
end Fifths

/-! ## Smooth -/

namespace Fifths
open Finset Real
noncomputable section

variable {N P l d p : ℕ} {T : ℕ → ℕ}

lemma no_large (h : d ∈ layer N P 0) (a : P ≤ p) : d.factorization p = 0 := by
  obtain ⟨hd,g⟩ := mem_filter.mp h
  by_contra ne
  have t := Nat.mem_primeFactors.mp (show p ∈ d.primeFactors from Finsupp.mem_support_iff.mpr ne)
  obtain ⟨j,k⟩ := mem_moduli.mp hd
  have e : p ∈ largePrimes N P := mem_filter.mpr ⟨mem_primesTo.mpr
    ⟨(Nat.le_of_dvd j t.2.1).trans k,t.1⟩,a⟩
  have b : d.factorization p ≤ grade N P d :=
    single_le_sum (f:=fun q => d.factorization q) (fun _ _ => Nat.zero_le _) e
  omega

lemma smooth_count (u : N ≤ 2^l) (P : ℕ) : (layer N P 0).card ≤ (l+1)^P := by
  let box := Fintype.piFinset (fun _ : Fin P => range (l+1))
  have c : box.card = (l+1)^P := by rw [Fintype.card_piFinset_const,card_range]
  rw [← c]
  apply card_le_card_of_injOn (fun d (i : Fin P) => d.factorization i.val)
  · intro d hd
    refine Fintype.mem_piFinset.mpr fun p => mem_range.mpr (Nat.lt_succ_of_le ?_)
    by_cases q : p.val.Prime
    · exact Nat.factorization_le_of_le_pow (((mem_moduli.mp (mem_filter.mp hd).1).2.trans u).trans
        (Nat.pow_le_pow_left q.two_le _))
    · rw [Nat.factorization_eq_zero_of_non_prime _ q]
      exact Nat.zero_le _
  · intro d hd e he h
    have eq : d.factorization = e.factorization := by
      ext p
      rcases lt_or_ge p P with v|v
      · exact congrFun h ⟨p,v⟩
      · rw [no_large hd v,no_large he v]
    have a := (mem_moduli.mp (mem_filter.mp hd).1).1.ne'
    have b := (mem_moduli.mp (mem_filter.mp he).1).1.ne'
    exact Nat.dvd_antisymm ((Nat.factorization_le_iff_dvd a b).mp eq.le)
      ((Nat.factorization_le_iff_dvd b a).mp eq.ge)

def overhead (N P l : ℕ) := exp (capExp N P) * ((l:ℝ)+1)^P

theorem sum_budget (n : 1 ≤ N) (u : N ≤ 2^l) (b : 1 < P) (t : Budget N T) :
    ∑ d ∈ moduli N, (T d:ℝ) ≤ overhead N P l * T 1 := by
  apply (layers_sum n b t).trans
  rw [overhead,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  calc
    _ ≤ ∑ _ ∈ layer N P 0, (T 1:ℝ) := by
      apply sum_le_sum
      intro d hd
      apply Nat.cast_le.mpr
      simpa using t.mono 1 d Nat.one_pos (mem_moduli.mp (mem_filter.mp hd).1).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast smooth_count u P

end
end Fifths

/-! ## Sieve -/

namespace Fifths
open Finset Real
noncomputable section

variable {N P l m : ℕ} {S : Finset Site}

theorem divisor_sieve (u : N ≤ 2^l) (b : 1 < P) (hm : 0 < m) (s : m ≤ N) :
    (m.divisors.card:ℝ) ≤ overhead N P l := by
  have e : m.divisors = (moduli N).filter (fun d => d ∣ m) := by
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_moduli]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm,(Nat.le_of_dvd hm h.1).trans s⟩,h.1⟩,
      fun h => ⟨h.2,hm.ne'⟩⟩
  have t := sum_budget (hm.trans_le s) u b (divisor_budget hm s)
  rw [e]
  simpa [divides,sum_boole] using t

theorem first_sieve (n : 1 ≤ N) (u : N ≤ 2^l) (b : 1 < P) (s : S ⊆ board N)
    (h : Full (sites S) 1) :
    (sieveCost S N:ℝ) ≤ 4 * overhead N P l * weight (sites S) 1 := by
  rw [sieveCost,Nat.cast_sum,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_budget n u b (site_budget n s h))
    (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  rw [cost_sites]
  obtain ⟨a,ha,e⟩ := (h.all d).min
  rw [← e]
  exact_mod_cast mass_bound ha

lemma divisor_board (u : N ≤ 2^l) (b : 1 < P) (s : S ⊆ board N) {L : ℕ}
    (hl : overhead N P l ≤ L) : DivBound S L := by
  intro x hx y hy ne
  exact Nat.cast_le (α:=ℝ) |>.mp ((divisor_sieve u b (common_pos ne)
    (board_gcd s x hx y hy)).trans hl)

end
end Fifths
