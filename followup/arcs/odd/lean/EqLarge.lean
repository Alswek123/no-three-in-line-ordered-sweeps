import EqQuartet
noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

/-- If the full odd count comes from the cost, all contributions are
multiples of eight. This treats the endpoint q=11. -/
theorem eight_of_cost_eq (h : P.cost = P.odds.card) : 8 ∣ P.odds.card := by
  rw [P.odd_weight] at h ⊢
  have hz : ∑ z ∈ P.sites, (if 3 ≤ P.wt z then P.wt z % 2 else 0) = 0 := by
    simp only [weight,sum_add_distrib,← P.cost_eq] at h
    omega
  apply dvd_sum
  intro z hmem
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz z hmem
  unfold weight
  rw [e,add_zero]
  by_cases h3 : 3 ≤ P.wt z
  · rw [if_pos h3] at e
    obtain ⟨k,hk⟩ : ∃ k,P.wt z=2*k+2 := ⟨P.wt z/2-1,by omega⟩
    rw [hk,Nat.add_sub_cancel]
    rcases Nat.even_or_odd k with ⟨a,ha⟩|⟨a,ha⟩
    · exact ⟨a*(2*a+1),by rw [ha];ring⟩
    exact ⟨(2*a+1)*(a+1),by rw [ha];ring⟩
  rw [Nat.sub_eq_zero_of_le (by omega : P.wt z ≤ 2),mul_zero]
  exact dvd_zero _

theorem quartic_pair {q : ℕ} (hq : 11 ≤ q) (hm : Fintype.card ι = q+2)
    (eq : P.odds.card = 2*q-2) :
    ∃ e ≤ 4, ∃ g u, P.data.Least univ e g u ∧ e*(q+2-e) ≤ 2*P.cost := by
  have cj := P.cost_le
  have lt : 2*P.cost < tri (q-3+1) := by
    have h := tri_twice (q-3+1)
    rw [show q-3+1=q-2 by omega, show q-2+1=q-1 by omega] at h
    rw [show q-3+1=q-2 by omega]
    have a : q-2 ≥ 9 := by omega
    have h' := Nat.mul_le_mul_right (q-1) a
    omega
  obtain ⟨e,he,g,u,ok⟩ := P.data.choose_least (s:=univ) (d:=q-3)
    (by rw [card_univ,hm];omega) (P.data.has_pair P.compatible univ _ lt)
  have hd : e*(q+2-e) ≤ 2*P.cost := by rw [← hm];exact P.bound ok
  refine ⟨e,?_,g,u,ok,hd⟩
  by_contra! h
  obtain ⟨a,ha⟩ : ∃ a,e=a+5 := ⟨e-5,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b,q+2-e=b+5 := ⟨q+2-e-5,by omega⟩
  rw [hb,ha] at hd
  have h1 : q=a+b+8 := by omega
  have lb : 5*q ≤ 2*P.cost+15 := by nlinarith
  have := P.eight_of_cost_eq (by omega)
  omega

theorem large_triples (ht : (2:K) ≠ 0) {q : ℕ} (hq : 11 ≤ q) (hm : Fintype.card ι = q+2)
    (eq : P.odds.card = 2*q-2) : P.Triples := by
  obtain ⟨e,he,g,u,ok,bnd⟩ := P.quartic_pair hq hm eq
  by_cases e3 : e ≤ 3
  · exact P.only_three ok.ok ok.un (ok.right.trans e3)
  rw [show e=4 by omega] at bnd
  have deg := ok.right.trans he
  have lim (z) (hz : z ∈ P.rich) : P.wt z ≤ 4 := by
    by_contra! big
    apply ok.un
    apply P.L.small_zero (P.through z) _ (lt_of_le_of_lt deg big)
    intro i hi
    by_contra n
    have h := natDegree_le_of_dvd (P.through_pole ok.ok hz hi) n
    rw [natDegree_pow,natDegree_X_sub_C,mul_one] at h
    have hb := (td_eval (P.L.small i)).trans deg
    omega
  let S := P.sites.filter fun z => P.wt z = 4
  have many : 1 < S.card := by
    have f (z) (hz : z ∈ P.sites) : 4*(P.wt z*(P.wt z-2)) =
        3*weight (P.wt z) + (if P.wt z = 4 then 8 else 0) := by
      have ub : P.wt z ≤ 4 := by
        by_contra! h
        exact (not_le.mpr h) (lim z (mem_filter.mpr ⟨hz,by omega⟩))
      rcases (show P.wt z = 0 ∨ P.wt z = 1 ∨ P.wt z = 2 ∨ P.wt z = 3 ∨ P.wt z = 4 by omega)
        with a|a|a|a|a <;> rw [a] <;> decide
    have tot := sum_congr (s₁:=P.sites) rfl f
    rw [← mul_sum,← P.cost_eq,sum_add_distrib,← mul_sum,← P.odd_weight,← sum_filter,
      sum_const,smul_eq_mul] at tot
    change 4*P.cost = 3*P.odds.card + S.card*8 at tot
    omega
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp many
  obtain ⟨zs,hz⟩ := mem_filter.mp hz
  obtain ⟨ws,hw⟩ := mem_filter.mp hw
  exact False.elim (P.two_quartets ht ok.ok deg ok.un (mem_filter.mpr ⟨zs,by omega⟩)
    (mem_filter.mpr ⟨ws,by omega⟩) hz hw ne)

/-- For equality and q at least 11 all rich sites have multiplicity
three and lie on a single member of the original arrangement. -/
theorem large_hub (ht : (2:K) ≠ 0) {q : ℕ} (hq : 11 ≤ q) (hm : Fintype.card ι = q+2)
    (eq : P.odds.card = 2*q-2) :
    P.Triples ∧ ∃ i, ∀ z ∈ P.rich, i ∈ P.through z := by
  have tr := P.large_triples ht hq hm eq
  exact ⟨tr,P.triple_hub ht (by omega : 9 ≤ q) hm eq tr⟩
end Pencil
end OddSecants
