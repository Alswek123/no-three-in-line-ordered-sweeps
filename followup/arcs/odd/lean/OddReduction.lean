import OddCover

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

/-- The denominator has enough repeated factors at a multiple point. -/
theorem through_pole {g u : Bi K} (hf : P.data.fit univ g u)
    {z : K × K} (hz : z ∈ P.rich) {i : ι} (hi : i ∈ P.through z) :
    (X-C z.1)^(2*(P.wt z - 2)) ∣ u.eval (P.L.line i) := by
  have hr := P.mem_rich.mp hz
  have he : (P.linesAt z.1 (P.val i z.1)).card = P.wt z := by
    rw [P.through_iff.mp hi];rfl
  have h := P.pole hr.1 (i:=i) (by rw [he];omega) (hf i (mem_univ i))
  rw [he] at h
  exact h

theorem only_three {g u : Bi K} (hf : P.data.fit univ g u) (n : u ≠ 0)
    (hu : td u ≤ 3) : P.Triples := by
  intro z hz
  have h3 := (P.mem_rich.mp hz).2
  by_contra h
  have h4 : 4 ≤ P.wt z := by omega
  apply n
  apply P.L.small_zero (P.through z) _ (lt_of_le_of_lt hu h4)
  intro i hi
  by_contra he
  have hp := natDegree_le_of_dvd (P.through_pole hf hz hi) he
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hp
  have hb := (td_eval (P.L.small i)).trans hu
  omega

structure Small (g u : Bi K) : Prop where
  triples : P.Triples
  many : 2 < P.rich.card
  separate : ∀ i : ι, ¬ ∀ z ∈ P.rich,i ∈ P.through z
  gdeg : td g ≤ 2
  udeg : td u ≤ 2
  un : u ≠ 0
  fits : P.data.fit univ g u

theorem numerical {q j : ℕ} (hq : 3 ≤ q) (hj : 2*j ≤ 4*q-12) :
    2*j < tri (q-2+1) := by
  have h := tri_twice (q-2+1)
  obtain ⟨b,hb⟩ : ∃ b, q=b+3 := ⟨q-3,by omega⟩
  rw [hb] at h hj
  rw [show b+3-2+1=b+2 by omega] at h
  rw [hb,show b+3-2+1=b+2 by omega]
  have : 2*j ≤ 4*b := by omega
  by_cases h2 : b ≤ 1
  · nlinarith
  by_cases h3 : b = 2
  · nlinarith
  have hb' : 3*b ≤ b*b := Nat.mul_le_mul_right b (by omega)
  nlinarith

theorem reduce (ht : (2:K) ≠ 0) {q : ℕ} (hq : 3 ≤ q) (odd : Odd q)
    (hm : Fintype.card ι = q+2) (hsmall : P.odds.card < 2*q-2) :
    ∃ g u,P.Small g u := by
  have hc : 2*P.cost ≤ 4*q-12 := by
    obtain ⟨t,he⟩ := P.four
    obtain ⟨k,hk⟩ := odd
    have h := P.cost_le
    omega
  have ex := P.data.has_pair P.compatible univ (q-2) (numerical hq hc)
  obtain ⟨e,he,g,u,ok⟩ := P.data.choose_least (d:=q-2) (s:=univ)
    (by rw [card_univ,hm];omega) ex
  have hd : e*(q+2-e) ≤ 2*P.cost := by
    rw [← hm];exact P.bound ok
  have e3 : e ≤ 3 := by
    by_contra! h
    obtain ⟨r,hr⟩ : ∃ r,q+2-e = r+4 := ⟨q+2-e-4,by omega⟩
    obtain ⟨k,hk⟩ : ∃ k,e=k+4 := ⟨e-4,by omega⟩
    rw [hr,hk] at hd
    have : q=r+k+6 := by omega
    have : 2*P.cost+12 ≤ 4*q := by omega
    nlinarith
  have tr := P.only_three ok.ok ok.un (ok.right.trans e3)
  obtain ⟨jval,oval⟩ := P.count3 tr
  have e2 : e ≤ 2 := by
    by_contra! h
    rw [show e=3 by omega] at hd
    omega
  have hb := P.covered_card ht tr
  obtain ⟨k,hk⟩ := odd
  refine ⟨g,u,tr,by omega,?_,ok.left.trans e2,ok.right.trans e2,ok.un,ok.ok⟩
  intro i hall
  have := P.concurrent_bound ht tr i hall
  omega

end Pencil
end OddSecants
