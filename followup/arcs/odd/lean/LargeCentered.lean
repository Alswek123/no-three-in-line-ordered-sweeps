import LargeDescend
import OddAffine

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {F ι : Type*} [Field F] [Fintype ι]

theorem centered [IsAlgClosed K] (h2 : (2:K) ≠ 0)
    (s : Shift F K) (v : ι → F × F)
    {q a : ℕ} (hq : RangeQ a q) (hm : Fintype.card ι = q+1+a)
    {P : Pencil ι K} {B : Finset K} (Q : Pair P B a)
    (lines : ∀ i,P.L.line i = s.graph (v i)) :
    ∃ S : Finset ι, Fintype.card ι ≤ S.card + (18*a+3) ∧
      ∃ w : F × F, ∃ A B C D E : F, (D ≠ 0 ∨ E ≠ 0) ∧
      ∀ i ∈ S, quad A B C D E ((v i).1-w.1) ((v i).2-w.2) = 0 := by
  obtain ⟨r,hd,S,⟨i,hi⟩,hs,ht⟩ := Q.forced h2 hq hm
  have g (j : ι) : coords (P.L.line j) = (s.slope (v j),s.f (v j).1) := by
    rw [lines];exact coords_line (s.slope (v j),s.f (v j).1)
  simp only [g] at ht
  obtain ⟨x,hx⟩ := ht i hi
  obtain ⟨A,B',C,D,hn,hd',rel⟩ := dual_relation hd hx
  obtain ⟨a,b,c,d,e,he,hf⟩ := relation_quad h2 hn hd' s.u x
  obtain ⟨a',b',c',d',e',he',hf'⟩ := descend s.f a b c d e he
  refine ⟨S,hs,v i,a',b',c',d',e',he',?_⟩
  intro j hj
  obtain ⟨y,hy⟩ := ht j hj
  apply hf'
  have h : s.f ((v j).2-(v i).2) - s.u*s.f ((v j).1-(v i).1) =
      s.slope (v j)-s.slope (v i) := by
    simp only [Shift.slope,map_sub]
    ring
  rw [← hf,h,map_sub]
  exact rel _ y hy

def extendedShift (F : Type*) [Field F] : Shift F (AlgebraicClosure (RatFunc F)) where
  f := (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))).comp (genericShift F).f
  u := algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) (genericShift F).u
  fresh t h := (genericShift F).fresh t
    ((algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))).injective h)

end Larger

end OddSecants
