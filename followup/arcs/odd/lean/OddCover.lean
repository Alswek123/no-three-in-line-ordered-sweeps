import OddCompatible
import OddCount

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

theorem triangle {x y z : K} (ht : (2:K) ≠ 0) (hx : x ≠ 0)
    (a : x = -y) (b : x = -z) (c : y = -z) : False := by
  exact mul_ne_zero ht hx (by linear_combination a + b - c)

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

def blank := univ.filter (fun i => (P.single i).card = 0)

theorem blank_wt {i : ι} (h : i ∈ P.blank) {a : K} (ha : a ∈ P.A) :
    P.wt (P.mark i a) ≤ 2 := by
  have hz := (mem_filter.mp h).2
  rw [P.line_cost] at hz
  have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz a ha
  omega

theorem blank_ratio {i : ι} (hi : i ∈ P.blank) :
    ∃ c : K, c ≠ 0 ∧ ∀ a : K, (P.T i).eval a = c*(P.D i).eval a := by
  have h := (mem_filter.mp hi).2
  have et := eq_C_of_natDegree_eq_zero (show (P.T i).natDegree = 0 from
    (sep_deg _).trans h)
  have ed := eq_C_of_natDegree_eq_zero ((P.D_deg i).trans h)
  have tn := P.T_ne i
  have dn := P.D_ne i
  rw [et] at tn
  rw [ed] at dn
  simp only [ne_eq,C_eq_zero] at tn dn
  refine ⟨(P.T i).coeff 0 / (P.D i).coeff 0,div_ne_zero tn dn,?_⟩
  intro a
  rw [et,ed,eval_C,eval_C,coeff_C_zero,coeff_C_zero,div_mul_cancel₀ _ dn]

theorem blank_flip {i j : ι} (ij : i ≠ j) (hi : i ∈ P.blank) {x y : K}
    (hx : ∀ a, (P.T i).eval a = x*(P.D i).eval a)
    (hy : ∀ a, (P.T j).eval a = y*(P.D j).eval a) : x = -y := by
  obtain ⟨a,ha,he⟩ := P.meet ij
  change P.val i a = P.val j a at he
  have hs : (P.linesAt a (P.val i a)).card = 2 :=
    le_antisymm (P.blank_wt hi ha) (P.two ij he)
  have di := P.ordinary_D ij ha he hs
  have dj := P.ordinary_D ij.symm ha he.symm (by rw [← he];exact hs)
  have e := P.sign ij he hs
  rw [hx,hy] at e
  apply mul_right_cancel₀ (mul_ne_zero di dj)
  linear_combination e

theorem blank_card (ht : (2:K) ≠ 0) : P.blank.card ≤ 2 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp h
  obtain ⟨u,hu,eu⟩ := P.blank_ratio hi
  obtain ⟨v,_,ev⟩ := P.blank_ratio hj
  obtain ⟨w,_,ew⟩ := P.blank_ratio hk
  exact triangle ht hu (P.blank_flip ij hi eu ev) (P.blank_flip ik hi eu ew)
    (P.blank_flip jk hj ev ew)

theorem covered {i : ι} (h : i ∉ P.blank) : ∃ z ∈ P.rich,i ∈ P.through z := by
  have hn : (P.single i).card ≠ 0 := by simpa [blank] using h
  rw [P.line_cost] at hn
  obtain ⟨a,ha,hu⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine ⟨P.mark i a,P.mem_rich.mpr ⟨ha,?_⟩, P.through_iff.mpr rfl⟩
  omega

def Triples : Prop := ∀ z ∈ P.rich,P.wt z = 3

theorem covered_card (ht : (2:K) ≠ 0) (t : P.Triples) :
    Fintype.card ι ≤ 2+3*P.rich.card := by
  have sub : univ ⊆ P.blank ∪ P.rich.biUnion P.through := by
    intro i _
    by_cases h : i ∈ P.blank
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr (P.covered h))
  have e : (∑ z ∈ P.rich,(P.through z).card) = 3*P.rich.card := by
    change (∑ z ∈ P.rich,P.wt z) = _
    rw [sum_congr rfl (g:=fun _ => 3) (fun z hz => t z hz),sum_const,smul_eq_mul,mul_comm]
  rw [← card_univ]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add (P.blank_card ht) (card_biUnion_le.trans e.le)))

theorem concurrent_bound (ht : (2:K) ≠ 0) (t : P.Triples) (i : ι)
    (throughall : ∀ z ∈ P.rich,i ∈ P.through z) :
    Fintype.card ι ≤ 3+2*P.rich.card := by
  let f := fun z => (P.through z).erase i
  have sub : univ ⊆ (insert i P.blank) ∪ P.rich.biUnion f := by
    intro j _
    by_cases h : j ∈ insert i P.blank
    · exact mem_union_left _ h
    simp only [mem_insert,not_or] at h
    obtain ⟨z,hz,hj⟩ := P.covered h.2
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_erase.mpr ⟨h.1,hj⟩⟩)
  have e : (∑ z ∈ P.rich,(f z).card) = 2*P.rich.card := by
    rw [sum_congr rfl (g:=fun _ => 2) (fun z hz => by
      rw [show (f z).card = P.wt z - 1 from card_erase_of_mem (throughall z hz),t z hz]),
      sum_const,smul_eq_mul,mul_comm]
  have hi : (insert i P.blank).card ≤ 3 :=
    (card_insert_le i _).trans (by have := P.blank_card ht;omega)
  rw [← card_univ]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add hi (card_biUnion_le.trans e.le)))

theorem count3 (t : P.Triples) :
    P.cost = 3*P.rich.card ∧ P.odds.card = 4*P.rich.card := by
  have sub : P.rich ⊆ P.sites := filter_subset _ _
  have low {z} (hz : z ∈ P.sites) (hr : z ∉ P.rich) : P.wt z ≤ 2 := by
    by_contra! h
    exact hr (mem_filter.mpr ⟨hz,h⟩)
  constructor
  · rw [P.cost_eq,← sum_subset sub (fun z hz hr => by
      rw [Nat.sub_eq_zero_of_le (low hz hr),mul_zero])]
    rw [sum_congr rfl (g:=fun _ => 3) (fun z hz => by simp [t z hz,weight]),
      sum_const,smul_eq_mul,mul_comm]
  · rw [P.odd_weight,← sum_subset sub (fun z hz hr => by
      have := low hz hr
      simp [weight,Nat.sub_eq_zero_of_le this,show ¬3 ≤ P.wt z by omega])]
    rw [sum_congr rfl (g:=fun _ => 4) (fun z hz => by simp [t z hz,weight]),
      sum_const,smul_eq_mul,mul_comm]

end Pencil
end OddSecants
