import LargeAxes

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {F : Type*} [Field F]

def orient (w : F × F) (D E d e a b c s : F) (v : Vec F) : Vec F :=
  let u := ux d e (v.1-w.1*v.2.2) (v.2.1-w.2*v.2.2)
  let t := ux D E (v.1-w.1*v.2.2) (v.2.1-w.2*v.2.2)
  (a*u,-(b*u+c*t+s*v.2.2),a*t)

def rotate (w : F × F) {D E d e a s : F} (b c : F) (hd : d*E-e*D ≠ 0)
    (ha : a ≠ 0) (hs : s ≠ 0) : Projectivity F where
  f := orient w D E d e a b c s
  inj := by
    rintro ⟨x,y,z⟩ ⟨p,q,r⟩ h
    simp only [orient,Prod.mk.injEq] at h
    obtain ⟨h1,h2,h3⟩ := h
    have eu := mul_left_cancel₀ ha h1
    have et := mul_left_cancel₀ ha h3
    rw [eu,et,neg_inj,add_right_inj] at h2
    have ez := mul_left_cancel₀ hs h2
    obtain ⟨ex,ey⟩ := same_axes hd eu et
    rw [ez] at ex ey
    exact Prod.ext (sub_left_inj.mp ex) (Prod.ext (sub_left_inj.mp ey) ez)
  scale := by
    rintro k ⟨x,y,z⟩
    ext <;> simp [orient,ux] <;> ring
  add := by
    rintro ⟨x,y,z⟩ ⟨p,q,r⟩
    ext <;> simp [orient,ux] <;> ring

variable [Fintype F]

theorem on_conic (p : PG F) :
    p ∈ conic F ↔ (rep p).1^2 = (rep p).2.1 * (rep p).2.2 := by
  rcases p with ⟨x,y⟩|(_|m) <;> simp [conic,parab,rep]

theorem rotate_inc (w : F × F) {D E d e a b c s : F} (hd : d*E-e*D ≠ 0)
    (ha : a ≠ 0) (hs : s ≠ 0) (p : F × F)
    (h : let x := p.1-w.1
         let y := p.2-w.2
         a * (ux d e x y)^2 + ux D E x y * (b*ux d e x y+c*ux D E x y+s) = 0) :
    (rotate w b c hd ha hs).act (.inl p) ∈ conic F := by
  obtain ⟨k,_,he⟩ := (rotate w b c hd ha hs).act_scale (.inl p)
  rw [on_conic,he]
  simp [rotate,orient,rep]
  linear_combination (k^2*a)*h

end Larger

end OddSecants
