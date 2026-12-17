import AreaMixed
import AreaLocal

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

namespace Remainder
variable [Fintype I] [Field F] [Fintype F]
variable {w : I → R} {v : I → F × F} {i j k : I} {c d : C}

theorem sites (l : AffLine F) :
    Fintype.card F ≤ (affThrough (fun t : F × F => t) l).card := by
  let param : F → F × F := fun x => match l.1 with
    | none => (l.2,x)
    | some m => (x,l.2+m*x)
  have h (x : F) : param x ∈ affThrough (fun t : F × F => t) l := by
    rw [mem_aff]
    cases e : l.1 <;> simp [param,intercept,e]
  have inj : Function.Injective param := by
    intro x y eq
    cases e : l.1 <;> simp [param,e] at eq
    · exact eq
    exact eq.1
  rw [← card_univ,← card_image_of_injective _ inj]
  exact card_le_card (image_subset_iff.mpr (fun x _ => h x))

theorem two_lines {l r : AffLine F} (ne : l ≠ r) :
    2*Fintype.card F ≤ (affThrough id l ∪ affThrough (id : F × F → _) r).card+1 := by
  let U := affThrough (fun t : F × F => t) l
  let V := affThrough (fun t : F × F => t) r
  have z : (U ∩ V).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨x,y⟩ := mem_inter.mp ha
    obtain ⟨u,d⟩ := mem_inter.mp hb
    have x1 : intercept l.1 a = l.2 := mem_aff.mp x
    have y1 : intercept r.1 a = r.2 := mem_aff.mp y
    have x2 : intercept l.1 b = l.2 := mem_aff.mp u
    have y2 : intercept r.1 b = r.2 := mem_aff.mp d
    by_contra neq
    have s := Oval.dir_unique neq _ (x1.trans x2.symm)
    have t := Oval.dir_unique neq _ (y1.trans y2.symm)
    have e := s.trans t.symm
    exact ne (Prod.ext e (x1.symm.trans ((congrArg (fun m => intercept m a) e).trans y1)))
  have hc := card_union_add_card_inter U V
  have h1 : Fintype.card F ≤ U.card := sites l
  have h2 : Fintype.card F ≤ V.card := sites r
  change 2*Fintype.card F ≤ (U ∪ V).card+1
  omega

theorem at_most_one (h : Function.Injective v) (big : Fintype.card I = 21)
    (sz : Fintype.card F = 5) : (twos v).card ≤ 1 := by
  apply card_le_one.mpr
  intro l hl r hr
  by_contra ne
  let U := affThrough (fun t : F × F => t) l ∪ affThrough (fun t : F × F => t) r
  let S := affThrough v l ∪ affThrough v r
  have hu : 2*Fintype.card F ≤ U.card+1 := two_lines ne
  have hs : S.card ≤ 4 := by
    have a := card_union_le (affThrough v l) (affThrough v r)
    rw [(mem_filter.mp hl).2,(mem_filter.mp hr).2] at a
    exact a
  have sub : (univ.image v) ∩ U ⊆ S.image v := by
    intro p hp
    obtain ⟨a,b⟩ := mem_inter.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    refine mem_image.mpr ⟨i,?_,rfl⟩
    rcases mem_union.mp b with e|e
    · exact mem_union_left _ (mem_aff.mpr ((mem_aff (v:=fun t : F × F => t) (i:=v i)).mp e))
    exact mem_union_right _ (mem_aff.mpr ((mem_aff (v:=fun t : F × F => t) (i:=v i)).mp e))
  have lo := (card_le_card sub).trans card_image_le
  have e := card_union_add_card_inter (univ.image v) U
  rw [card_image_of_injective _ h,card_univ] at e
  have b := card_le_univ ((univ.image v) ∪ U)
  rw [Fintype.card_prod,sz] at b
  omega

namespace Mixed
variable (mx : Mixed w v)
include mx

theorem isolates : Isolates w v := by
  intro i j ij e
  obtain ⟨d,hd⟩ := shared_direction (v i) (v j)
  let l : AffLine F := (d,intercept d (v i))
  have hi : intercept l.1 (v i) = l.2 := rfl
  have hj : intercept l.1 (v j) = l.2 := hd.symm
  refine ⟨l,?_⟩
  ext k
  rw [mem_aff,mem_insert,mem_singleton]
  constructor
  · intro hk
    by_contra bad
    obtain ⟨ki,kj⟩ := not_or.mp bad
    exact mx.sep _ _ _ ij (Ne.symm ki) (Ne.symm kj) (by simp [det,e])
      (det_line (v:=v) (l:=l) (i:=i) (j:=j) (k:=k) hi hj hk)
  rintro (rfl|rfl) <;> assumption

theorem five (sz : Fintype.card F = 5) : False := by
  have h : Function.Injective v := by
    intro i j e
    by_contra ij
    have h1 := mx.color_pair (mx.cross ij e)
    have h2 := mx.crossing ij e
    omega
  have n : Fintype.card I = 21 := by rw [mx.size,sz]
  have U := at_most_one h n sz
  have u (i : I) : (load2 v i).card ≤ 1 := (card_le_card (filter_subset _ _)).trans U
  have a := many_twos w (charge_twos mx.isolates u)
  rw [R_size] at a
  omega
end Mixed

theorem twenty : Limit 20 20 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply reduce_to
  intro J _ P h n
  exact (mixed_of (q:=5) (by decide) (by decide) P h n).five (ZMod.card _)

end Remainder

end LatticeAreas
