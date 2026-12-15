import OddPencil

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

def mark (i : ι) (a : K) := (a,P.val i a)
def through (z : K × K) := P.linesAt z.1 z.2
def wt (z : K × K) := (P.through z).card
def sites := univ.biUnion (fun i => P.A.image (P.mark i))
def rich := P.sites.filter (fun z => 3 ≤ P.wt z)
def odds := P.sites.filter (fun z => Odd (P.wt z))
def cost := ∑ i,(P.single i).card

theorem through_iff {z : K × K} {i : ι} :
    i ∈ P.through z ↔ P.val i z.1 = z.2 := P.at_mem

theorem mem_sites {z : K × K} :
    z ∈ P.sites ↔ z.1 ∈ P.A ∧ (P.through z).Nonempty := by
  constructor
  · intro hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨ha,i,P.through_iff.mpr rfl⟩
  · rintro ⟨ha,i,hi⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨z.1,ha,Prod.ext rfl (P.through_iff.mp hi)⟩⟩

theorem site_pos {z : K × K} (hz : z ∈ P.sites) : 1 ≤ P.wt z :=
  card_pos.mpr (P.mem_sites.mp hz).2

theorem mark_mem {i : ι} {a : K} (ha : a ∈ P.A) : P.mark i a ∈ P.sites :=
  P.mem_sites.mpr ⟨ha,i,P.through_iff.mpr rfl⟩

theorem mem_rich {z : K × K} : z ∈ P.rich ↔ z.1 ∈ P.A ∧ 3 ≤ P.wt z := by
  rw [rich,mem_filter,P.mem_sites]
  constructor
  · rintro ⟨⟨ha,_⟩,h⟩; exact ⟨ha,h⟩
  rintro ⟨ha,h⟩
  exact ⟨⟨ha,card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) h)⟩,h⟩

theorem mark_inj (i : ι) : Function.Injective (P.mark i) :=
  fun _ _ h => congrArg Prod.fst h

theorem marked (i : ι) :
    P.sites.filter (fun z => i ∈ P.through z) = P.A.image (P.mark i) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hm,hi⟩ := mem_filter.mp hz
    exact mem_image.mpr ⟨z.1,(P.mem_sites.mp hm).1,Prod.ext rfl (P.through_iff.mp hi)⟩
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨P.mark_mem ha,P.through_iff.mpr rfl⟩

/-- Count incidences either by lines or by locations. -/
theorem incidence (f : ι → K × K → ℕ) :
    ∑ z ∈ P.sites, ∑ i ∈ P.through z, f i z = ∑ i,∑ a ∈ P.A,f i (P.mark i a) := by
  have h (z : K × K) : ∑ i ∈ P.through z, f i z =
      ∑ i, if i ∈ P.through z then f i z else 0 := by
    rw [← sum_filter]
    simp [through,linesAt]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,P.marked,sum_image (P.mark_inj i).injOn]

theorem per_line (i : ι) :
    ∑ a ∈ P.A,P.wt (P.mark i a) = 2*P.A.card := by
  have hm (a : K) : P.wt (P.mark i a) =
      ∑ j, if P.val j a = P.val i a then 1 else 0 := by
    rw [← sum_filter]
    simp [wt,through,mark,linesAt]
  simp_rw [hm]
  rw [sum_comm,← add_sum_erase univ _ (mem_univ i)]
  have h (j : ι) (hj : j ∈ univ.erase i) :
      (∑ a ∈ P.A, if P.val j a = P.val i a then 1 else 0 : ℕ) = 1 := by
    have ne := (mem_erase.mp hj).1
    obtain ⟨a,ha,he⟩ := P.meet ne
    rw [sum_eq_single_of_mem a ha]
    · simp [val,he]
    intro b _ nb
    exact if_neg (fun hb => nb (P.L.root_unique ne hb he))
  rw [sum_congr rfl h]
  simp [card_erase_of_mem,← P.count]
  omega

theorem line_cost (i : ι) :
    (P.single i).card = ∑ a ∈ P.A, (P.wt (P.mark i a)-2) := by
  have hi (a : K) : P.wt (P.mark i a) +
      (if P.wt (P.mark i a)=1 then 1 else 0) = 2+(P.wt (P.mark i a)-2) := by
    have hh : 1 ≤ P.wt (P.mark i a) := P.group_pos i a
    split <;> omega
  have h := sum_congr (s₁:=P.A) rfl (fun a _ => hi a)
  rw [sum_add_distrib,sum_add_distrib,P.per_line,← sum_filter,sum_const,sum_const] at h
  change (P.A.filter (fun a => P.wt (P.mark i a) = 1)).card = _
  simp only [smul_eq_mul,mul_one] at h
  omega

theorem cost_eq : P.cost = ∑ z ∈ P.sites, P.wt z*(P.wt z-2) := by
  unfold cost
  simp_rw [P.line_cost]
  rw [← P.incidence (fun _ z => P.wt z-2)]
  simp [wt]

def weight (n : ℕ) := n*(n-2) + if 3 ≤ n then n%2 else 0

theorem singles_eq : P.cost = ∑ z ∈ P.sites, if P.wt z = 1 then 1 else 0 := by
  have r := P.incidence (fun _ z => if P.wt z = 1 then 1 else 0)
  have e (i : ι) : (∑ a ∈ P.A, if P.wt (P.mark i a)=1 then 1 else 0 : ℕ) =
      (P.single i).card := by
    rw [← sum_filter,sum_const]
    exact (show (P.single i).card • (1:ℕ) = _ by simp)
  simp_rw [e] at r
  unfold cost
  rw [← r]
  apply sum_congr rfl
  intro z _
  rw [sum_const,smul_eq_mul]
  change P.wt z * _ = _
  split <;> simp_all

theorem odd_weight :
    P.odds.card = ∑ z ∈ P.sites, weight (P.wt z) := by
  simp only [weight,sum_add_distrib,← P.cost_eq, P.singles_eq]
  have e : P.odds.card = ∑ z ∈ P.sites, if Odd (P.wt z) then 1 else 0 := by
    rw [← sum_filter,sum_const]
    simp [odds]
  rw [e]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have := P.site_pos hz
  simp only [Nat.odd_iff]
  split_ifs <;> omega

theorem cost_le : P.cost ≤ P.odds.card := by
  rw [P.odd_weight,P.cost_eq]
  exact sum_le_sum fun _ _ => Nat.le_add_right _ _

theorem weight_four (n : ℕ) : 4 ∣ weight n := by
  by_cases h : n < 3
  · simp only [weight,if_neg (not_le.mpr h),Nat.sub_eq_zero_of_le (by omega : n ≤ 2)]
    simp
  have h3 : 3 ≤ n := by omega
  simp only [weight,if_pos h3]
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · refine ⟨k*(k-1),?_⟩
    rw [show n-2 = 2*(k-1) by omega,show n%2=0 by omega,hk]
    ring
  · refine ⟨k*k,?_⟩
    rw [show n%2=1 by omega]
    have := Nat.sub_add_cancel (show 2 ≤ n by omega)
    nlinarith

theorem four : 4 ∣ P.odds.card := by
  rw [P.odd_weight]
  exact dvd_sum fun _ _ => weight_four _

end Pencil
end OddSecants
