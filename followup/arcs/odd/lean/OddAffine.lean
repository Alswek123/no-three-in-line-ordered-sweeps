import OddDirection

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

theorem odd_order (h : Odd (Fintype.card F)) : 3 ≤ Fintype.card F := by
  obtain ⟨k,hk⟩ := h
  have := Fintype.one_lt_card (α := F)
  omega

theorem odd_char (h : Odd (Fintype.card F)) : (2:F) ≠ 0 := by
  have z := Equiv.sum_comp (Equiv.addRight (1:F)) (fun x : F => x)
  change (∑ x : F, (x + 1)) = ∑ x : F,x at z
  rw [sum_add_distrib,add_eq_left,sum_const,card_univ,nsmul_eq_mul,mul_one] at z
  obtain ⟨k,hk⟩ := h
  intro e
  rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one,e,zero_mul,zero_add] at z
  exact one_ne_zero z

abbrev AffLine (F : Type*) := Option F × F

def affThrough (v : ι → F × F) (l : AffLine F) :=
  univ.filter fun i => intercept l.1 (v i) = l.2

def affOdd (v : ι → F × F) : Finset (AffLine F) :=
  univ.filter fun l => Odd (affThrough v l).card

namespace Shift
variable (s : Shift F K) (v : ι → F × F) (hv : Function.Injective v)
  (hm : Fintype.card ι = Fintype.card F + 2)

def code (l : AffLine F) : K × K := (s.alpha l.1,s.beta l.1 l.2)

theorem through_code (l : AffLine F) :
    (s.pencil v hv hm).through (s.code l) = affThrough v l := by
  ext i
  rw [Pencil.through_iff,affThrough,mem_filter,and_iff_right (mem_univ i)]
  change (s.graph (v i)).eval (s.alpha l.1) = s.beta l.1 l.2 ↔ _
  rw [s.on_graph,(s.beta_inj _).eq_iff]

theorem lift_le : (s.pencil v hv hm).odds.card ≤ (affOdd v).card := by
  let P := s.pencil v hv hm
  refine le_trans (card_le_card (t := (affOdd v).image s.code) ?_) card_image_le
  intro z hz
  obtain ⟨ht,ho⟩ := mem_filter.mp hz
  obtain ⟨ha,i,hi⟩ := P.mem_sites.mp ht
  obtain ⟨t,_,h⟩ := mem_image.mp (show z.1 ∈ univ.image s.alpha from ha)
  let l : AffLine F := (t,intercept t (v i))
  have eq : s.code l = z := by
    refine Prod.ext h ?_
    have e := P.through_iff.mp hi
    change s.beta t (intercept t (v i)) = z.2
    rw [← s.on_graph,h]
    exact e
  apply mem_image.mpr
  refine ⟨l,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
  rw [← s.through_code v hv hm,eq]
  exact ho

end Shift

theorem affine_lower (h : Odd (Fintype.card F)) (v : ι → F × F)
    (hv : Function.Injective v) (hm : Fintype.card ι = Fintype.card F + 2) :
    2*Fintype.card F-2 ≤ (affOdd v).card := by
  let s := genericShift F
  have ht : (2:RatFunc F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using s.f.injective.ne (odd_char h)
  exact ((s.pencil v hv hm).lower_bound ht (odd_order h) h hm).trans (s.lift_le v hv hm)

end OddSecants
