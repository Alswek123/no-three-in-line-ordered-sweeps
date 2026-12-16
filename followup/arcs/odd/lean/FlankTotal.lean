import FlankLine
import FlankFlags

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}
variable {d j k u v w n y h a b c e : ℕ}

/-- The conic contributes both points of the secant, plus k points off it. -/
structure FrameData (A B : Finset (PG F)) (l : PG F) (d k : ℕ) : Prop where
  sec : multiplicity (conic F) l=2
  sel : A ⊆ conic F
  off : multiplicity A l=0
  ac : A.card=k
  sub : B ⊆ linePoints l
  ends : (conic F ∩ B).card=2
  sz : k+B.card=d

theorem FrameData.dis (r : FrameData A B l d k) : Disjoint A B := by
  have i := r.off
  rw [as_inter,card_eq_zero] at i
  exact (disjoint_iff_inter_eq_empty.mpr i).mono_right r.sub

theorem FrameData.size (r : FrameData A B l d k) :
    (A ∪ B).card=d ∧ (conic F ∩ (A ∪ B)).card=k+2 := by
  constructor
  · rw [card_union_of_disjoint r.dis,r.ac,r.sz]
  rw [inter_union_distrib_left,inter_eq_right.mpr r.sel,
    card_union_of_disjoint (r.dis.mono_right inter_subset_right),r.ac,r.ends]

theorem FrameData.cost (r : FrameData A B l d k) (h : Odd (Fintype.card F)) :
    pairedTotal (A ∪ B) + 2*(oddSecants (conic F) ∩ oddSecants (A ∪ B)).card+
        k^2+k =
      2*(k*B.card)+4+4*((exterior F ∩ B).card+(missed A B).card)+paired B.card := by
  have f := sum_congr (s₁:=univ) rfl
    (fun x _ => off_cost (odd_char h) r.sel r.sub r.sec r.off r.dis x)
  have c : (∑ x, if x ∈ missed A B then 1 else 0)=(missed A B).card := by
    simp
  simp only [sum_add_distrib,← mul_sum,across,over_lines,second_moment,first_moment,
    cross_flags r.dis,tangent_selected (odd_char h) r.sel,tangent_tally h B,r.ac,r.ends,
    c,sum_ite_eq,mem_univ,if_true] at f
  unfold pairedTotal
  nlinarith only [f]

theorem FrameData.value (r : FrameData A B l d k) :
    (conic F ∆ (A ∪ B)).card+2*(k+2)=Fintype.card F+1+d := by
  have x := delta_size (conic F) (A ∪ B)
  rw [conic_size,r.size.1,r.size.2] at x
  exact x

theorem FrameData.weight (r : FrameData A B l d k) (h : Odd (Fintype.card F))
    (even : Even d) :
    (oddSecants (conic F ∆ (A ∪ B))).card+2*j=Fintype.card F+1+d*Fintype.card F ↔
      2*j+3*k^2+k%2+2*k=2*d*k+4+4*((exterior F ∩ B).card+(missed A B).card) := by
  have y := delta_size (oddSecants (conic F)) (oddSecants (A ∪ B))
  rw [← linear,odd_conic_card (odd_char h)] at y
  have g := paired_odd (A ∪ B)
  rw [r.size.1] at g
  have s := r.sz
  have ha : paired B.card+k%2=B.card := by
    rw [Nat.even_iff] at even
    unfold paired
    omega
  have t := congrArg (fun n => n*k) s
  have b := r.cost h
  constructor <;> intro e <;> nlinarith only [s,t,ha,b,g,y,e]

end Larger.Inverse

end OddSecants
