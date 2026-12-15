import OddStandard
noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

/-- A cubic denominator is available in the case of triples only. -/
theorem cubic_pair {q : ℕ} (hq : 9 ≤ q) (hm : Fintype.card ι = q+2)
    (eq : P.odds.card = 2*q-2) (tr : P.Triples) :
    ∃ u : Bi K, u ≠ 0 ∧ td u ≤ 3 ∧ ∀ z ∈ P.rich, Twice u z := by
  obtain ⟨j,o⟩ := P.count3 tr
  have hj : 2*P.cost = 3*(q-1) := by omega
  have lt : 2*P.cost < tri (q-3+1) := by
    have h := tri_twice (q-3+1)
    rw [show q-3+1=q-2 by omega, show q-2+1=q-1 by omega] at h
    rw [show q-3+1=q-2 by omega]
    have a : q-2 ≥ 7 := by omega
    have h' := Nat.mul_le_mul_right (q-1) a
    omega
  obtain ⟨e,he,g,u,ok⟩ := P.data.choose_least (s:=univ) (d:=q-3)
    (by rw [card_univ,hm];omega) (P.data.has_pair P.compatible univ _ lt)
  have hd : e*(q+2-e) ≤ 2*P.cost := by
    rw [← hm];exact P.bound ok
  have e3 : e ≤ 3 := by
    by_contra! h
    obtain ⟨a,ha⟩ : ∃ a,e=a+4 := ⟨e-4,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b,q+2-e=b+4 := ⟨q+2-e-4,by omega⟩
    rw [hb,ha] at hd
    have h1 : q=a+b+6 := by omega
    have h2 : 2*P.cost + 3 = 3*q := by omega
    nlinarith
  refine ⟨u,ok.un,ok.right.trans e3,?_⟩
  intro z hz
  obtain ⟨i,hi,k,hk,ik⟩ := one_lt_card.mp (show 1 < P.wt z by rw [tr z hz];decide)
  apply P.two_propagate ik hi hk
  · simpa only [tr z hz] using P.through_pole ok.ok hz hi
  · simpa only [tr z hz] using P.through_pole ok.ok hz hk

def richOn (i : ι) := P.rich.filter (fun z => i ∈ P.through z)

theorem overlap {q : ℕ} (hq : 9 ≤ q) (hm : Fintype.card ι = q+2)
    (eq : P.odds.card = 2*q-2) (tr : P.Triples) :
    ∃ i : ι, 1 < (P.richOn i).card := by
  by_contra! h
  have hd : (↑P.rich : Set (K × K)).PairwiseDisjoint P.through := by
    intro z hz w hw ne
    apply disjoint_left.mpr
    intro i hi hi'
    exact (not_lt.mpr (h i)) (one_lt_card.mpr
      ⟨z,mem_filter.mpr ⟨hz,hi⟩,w,mem_filter.mpr ⟨hw,hi'⟩,ne⟩)
  have hle := card_le_univ (P.rich.biUnion P.through)
  rw [card_biUnion hd,hm] at hle
  change (∑ z ∈ P.rich,P.wt z) ≤ q+2 at hle
  rw [sum_congr rfl (g:=fun _ => 3) (fun z hz => tr z hz),sum_const,smul_eq_mul] at hle
  have := (P.count3 tr).2
  omega

theorem on_inj {i : ι} {z w : K × K} (hz : z ∈ P.richOn i) (hw : w ∈ P.richOn i)
    (ne : z ≠ w) : z.1 ≠ w.1 := by
  intro e
  apply ne
  exact Prod.ext e (((P.through_iff.mp (mem_filter.mp hz).2).symm.trans
    (congrArg (P.val i) e)).trans (P.through_iff.mp (mem_filter.mp hw).2))

theorem on_zero {i : ι} {u : Bi K} (d : td u ≤ 3) (h : ∀ z ∈ P.rich,Twice u z)
    (hi : 1 < (P.richOn i).card) : u.eval (P.L.line i) = 0 := by
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp hi
  have div (x) (hx : x ∈ P.richOn i) :=
    h x (mem_filter.mp hx).1 (P.L.line i) (P.through_iff.mp (mem_filter.mp hx).2)
  have cp := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (P.on_inj hz hw ne)))
  by_contra hn
  have b := (natDegree_le_of_dvd (cp.pow.mul_dvd (div z hz) (div w hw)) hn).trans
    ((td_eval (P.L.small i)).trans d)
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at b
  omega

end Pencil
end OddSecants
