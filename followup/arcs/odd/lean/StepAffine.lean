import StepPair
import LargeNormalize

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

def Budget (d q a s : ℕ) := s+(q+1+a)*(a-1) ≤ 2*d*(q+1) + d*d

theorem broad_affine {d a : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (ha : 1 ≤ a) (ho : Odd (Fintype.card F)) (v : ι → F × F) (hv : Function.Injective v)
    (hm : Fintype.card ι = Fintype.card F+1+a)
    (hs : Budget d (Fintype.card F) a (affOdd v).card) :
    (∀ l : AffLine F, (affThrough v l).card ≤ 4*width d+2) ∧
    ∃ S : Finset ι, Fintype.card ι ≤ S.card + (18*width d+3) ∧
      ∃ w : F × F, ∃ A B C D E : F, (D ≠ 0 ∨ E ≠ 0) ∧
      ∀ i ∈ S, quad A B C D E ((v i).1-w.1) ((v i).2-w.2) = 0 := by
  let s := extendedShift F
  have ht : (2:AlgebraicClosure (RatFunc F)) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using s.f.injective.ne (odd_char ho)
  obtain ⟨B,P,hb,free,lines,hA⟩ := make_pad s v hv ha hm
  have hj := P.cost_le.trans (lift_count s v lines hA)
  rw [hm,show B.card=a-1 by omega] at hj
  obtain ⟨Q⟩ := broad_pair hd hq ha hm free (hj.trans hs)
  obtain ⟨sq,se⟩ := shifts hd hq ha
  refine ⟨?_,centered ht s v sq (hm.trans se.symm) Q lines⟩
  intro l
  rw [← match_code s v lines]
  exact Q.concurrency _

theorem broad_parabola {d a : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (ha : 1 ≤ a) (ho : Odd (Fintype.card F)) (v : ι → F × F) (hv : Function.Injective v)
    (hm : Fintype.card ι = Fintype.card F+1+a)
    (hs : Budget d (Fintype.card F) a (affOdd v).card) :
    ∃ (T : Projectivity F) (S : Finset ι), Fintype.card ι ≤ S.card + (18*width d+3) ∧
      ∀ i ∈ S, T.act (.inl (v i)) ∈ conic F := by
  obtain ⟨small,S,hS,w,A,B,C,D,E,nz,h⟩ := broad_affine hd hq ha ho v hv hm hs
  obtain ⟨d',e,hde⟩ := axes nz
  obtain ⟨u,b,c,he⟩ := quad_axes A B C D E d' e
  have t (i) (hi : i ∈ S) :
      let x := (v i).1-w.1
      let y := (v i).2-w.2
      u*(ux d' e x y)^2 + ux D E x y * (b*ux d' e x y+c*ux D E x y+(d'*E-e*D)^2) = 0 := by
    dsimp
    rw [← he,h _ hi,mul_zero]
  have hn := pow_ne_zero 2 hde
  have big : 2*(4*width d+2) < S.card := by
    have e' := wide_le hd hq
    unfold width at *
    omega
  have hu := first_nonzero (w:=w) small big nz hn t
  exact ⟨rotate w b c hde hu hn,S,hS,fun i hi => rotate_inc w hde hu hn _ (t i hi)⟩

end Larger.Inverse

end OddSecants
