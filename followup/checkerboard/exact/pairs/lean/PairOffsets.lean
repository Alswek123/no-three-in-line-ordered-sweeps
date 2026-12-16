import PairPatch

/-! The omitted equations come from constants, the two equal coordinate
masses and the first three moments of the pooled law. -/
namespace PairTest
noncomputable section

structure Moments (e : Shape) : Prop where
  mass : (e.b-e.a)+(e.d-e.c) = 2
  mean : (e.b^2-e.a^2)+(e.d^2-e.c^2) = 2
  second : (e.b^3-e.a^3)+(e.d^3-e.c^3) = 4

structure Cubic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def poly (p : Cubic) (z : ℝ) := p.a+p.b*z+p.c*z^2+p.d*z^3
def offset (p : Cubic) (u v w r : ℝ) : Values
  | .x,z => u - r*z - 2*poly p z
  | .y,z => v + r*z - 2*p.d*z^3
  | .right,z => poly p z
  | .left,z => w + poly p z

theorem offset_step (x : Stick) (p : Cubic) (u v w r : ℝ) (h : Balanced x) :
    bill (offset p u v w r) x = 0 := by
  have sep (b : Bool) (s t : ℝ) :
      offset p u v w r (side b) s - offset p u v w r (side b) t = poly p s - poly p t := by
    cases b <;> simp [side,offset]
  unfold bill
  rw [sep,sep]
  simp only [offset,poly]
  linear_combination
    (r+2*p.b+2*p.c*(x.x+x.X)+2*p.d*(x.x^2+x.x*x.X+x.X^2))*h.x +
    (-r+2*p.d*(x.y^2+x.y*x.Y+x.Y^2))*h.y -
    (p.b+p.c*((x.x+x.y)+(x.X+x.Y))+
      p.d*((x.x+x.y)^2+(x.x+x.y)*(x.X+x.Y)+(x.X+x.Y)^2))*h.s -
    (p.b+p.c*((x.x-x.y)+(x.X-x.Y))+
      p.d*((x.x-x.y)^2+(x.x-x.y)*(x.X-x.Y)+(x.X-x.Y)^2))*h.d

theorem offset_goal {e : Shape} (h : Moments e) (p : Cubic) (u v w r : ℝ) :
    quota e (offset p u v w r) = 0 := by
  simp only [quota,offset,poly]
  linear_combination -p.b*h.mass - p.c*h.mean - p.d*h.second

theorem offset_fix {e : Shape} {xs : List Stick} (h : Moments e) (hs : sound xs)
    (p : Cubic) (u v w r : ℝ) {F : Values} (hf : Meets xs e (F-offset p u v w r)) :
    Meets xs e F := by
  have hb : collect xs (F-offset p u v w r) = collect xs F := by
    unfold collect
    congr 1
    apply List.map_congr_left
    intro x hx
    have ha : bill (F-offset p u v w r) x = bill F x-bill (offset p u v w r) x := by
      simp only [bill,Pi.sub_apply]
      ring
    rw [ha,offset_step x p u v w r (hs x hx),sub_zero]
  have hg : quota e (F-offset p u v w r) = quota e F-quota e (offset p u v w r) := by
    simp only [quota,Pi.sub_apply]
    ring
  unfold Meets at hf
  rw [hb,hg,offset_goal h,sub_zero] at hf
  exact hf

/- Interpolation at four ordered nodes by elementary Lagrange polynomials. -/
def triple (a b c x : ℝ) := (x-a)*(x-b)*(x-c)
def pieces (a b c d u v w z : ℝ) : Cubic :=
  ⟨-(u*b*c*d+v*a*c*d+w*a*b*d+z*a*b*c),
   u*(b*c+b*d+c*d)+v*(a*c+a*d+c*d)+w*(a*b+a*d+b*d)+z*(a*b+a*c+b*c),
   -(u*(b+c+d)+v*(a+c+d)+w*(a+b+d)+z*(a+b+c)),u+v+w+z⟩

theorem piece_eq (a b c d u v w z x : ℝ) :
    poly (pieces a b c d u v w z) x = u*triple b c d x + v*triple a c d x +
      w*triple a b d x + z*triple a b c x := by
  unfold poly pieces triple
  dsimp only
  ring

theorem interpolate (f : ℝ → ℝ) {a b c d : ℝ} (ab : a < b) (bc : b < c) (cd : c < d) :
    ∃ p : Cubic, poly p a = f a ∧ poly p b = f b ∧ poly p c = f c ∧ poly p d = f d := by
  let u := f a/triple b c d a
  let v := f b/triple a c d b
  let w := f c/triple a b d c
  let z := f d/triple a b c d
  have nz {x y h k : ℝ} (i : x ≠ y) (j : x ≠ h) (l : x ≠ k) :
      triple y h k x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr i) (sub_ne_zero.mpr j)) (sub_ne_zero.mpr l)
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  have a₀ := div_mul_cancel₀ (f a) (nz ab.ne ac.ne ad.ne)
  have b₀ := div_mul_cancel₀ (f b) (nz ab.ne' bc.ne bd.ne)
  have c₀ := div_mul_cancel₀ (f c) (nz ac.ne' bc.ne' cd.ne)
  have d₀ := div_mul_cancel₀ (f d) (nz ad.ne' bd.ne' cd.ne')
  refine ⟨pieces a b c d u v w z,?_,?_,?_,?_⟩
  · rw [piece_eq]
    simp [u,triple] at a₀ ⊢
    exact a₀
  · rw [piece_eq]
    simp [v,triple] at b₀ ⊢
    exact b₀
  · rw [piece_eq]
    simp [w,triple] at c₀ ⊢
    exact c₀
  · rw [piece_eq]
    simp [z,triple] at d₀ ⊢
    exact d₀

end
end PairTest
