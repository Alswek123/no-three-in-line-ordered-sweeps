import CyclicEight

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


namespace Eight
variable {I : Type*} [Fintype I]

def parity (x : Pt) : ZMod 2 × ZMod 2 := ((x.1.val:ZMod 2),(x.2.val:ZMod 2))

theorem half : ∀ x y : ZMod 8, (x.val:ZMod 2) = (y.val:ZMod 2) →
    ∃ u : ZMod 8, y = x + 2*u := by decide +kernel

theorem unit8 : ∀ d : ZMod 8, 4*d ≠ 0 → d*d = 1 := by decide +kernel

def transform (x u r : Pt) (d : ZMod 8) (w : Pt) : Pt :=
  (d*((w.1-x.1)*r.2-(w.2-x.2)*r.1), d*(u.1*(w.2-x.2)-u.2*(w.1-x.1)))

theorem change_det (x u r : Pt) (d : ZMod 8) (a b c : Pt) :
    det (transform x u r d a) (transform x u r d b) (transform x u r d c) =
      d*d*(u.1*r.2-u.2*r.1)*det a b c := by
  simp only [transform,det]
  ring

theorem same_parity_bound {v : I → Pt} (h : Safe v)
    (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ba : parity (v a) = parity (v b)) (ca : parity (v a) = parity (v c)) :
    Fintype.card I ≤ 8 := by
  let x := v a
  obtain ⟨s,sx⟩ := half x.1 (v b).1 (congrArg Prod.fst ba)
  obtain ⟨t,ty⟩ := half x.2 (v b).2 (congrArg Prod.snd ba)
  obtain ⟨k,kx⟩ := half x.1 (v c).1 (congrArg Prod.fst ca)
  obtain ⟨l,ly⟩ := half x.2 (v c).2 (congrArg Prod.snd ca)
  let d := s*l-t*k
  have u : d*d = 1 := by
    apply unit8
    intro z
    apply h a b c ab ac bc
    change det x (v b) (v c) = 0
    rw [det,sx,ty,kx,ly]
    unfold d at z
    linear_combination z
  let w := fun i => transform x (s,t) (k,l) d (v i)
  have H : Safe w := by
    intro i j r ij ir jr e
    unfold w at e
    rw [change_det,u,one_mul] at e
    change d*det (v i) (v j) (v r) = 0 at e
    apply h i j r ij ir jr
    rw [← one_mul (det _ _ _),← u,mul_assoc,e,mul_zero]
  apply normalized_limit H a b c ab ac bc
  · change transform x (s,t) (k,l) d x = _
    simp [transform,base0]
  · simp only [w,transform,base1,Prod.mk.injEq,sx,ty]
    unfold d at *
    constructor
    · linear_combination 2*u
    ring
  simp only [w,transform,base2,Prod.mk.injEq,kx,ly]
  unfold d at *
  constructor
  · ring
  linear_combination 2*u

theorem bound {v : I → Pt} (h : Safe v) : Fintype.card I ≤ 8 := by
  by_contra! bad
  let t := fun i => parity (v i)
  have ht := card_eq_sum_card_fiberwise (f:=t) (s:=univ) (t:=univ) (fun _ _ => mem_univ _)
  have m : ∑ _ : ZMod 2 × ZMod 2, (2:ℕ) < (univ : Finset I).card := by
    simp only [sum_const,card_univ,Fintype.card_prod,ZMod.card,smul_eq_mul]
    omega
  rw [ht] at m
  obtain ⟨r,_,hr⟩ := exists_lt_of_sum_lt m
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp hr
  exact (not_le.mpr bad) (same_parity_bound h a b c ab ac bc
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm))
end Eight

end CyclicTriples
