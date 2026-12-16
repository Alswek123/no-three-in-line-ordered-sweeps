import PairScheme

/-! A planar segment with four signed fluxes. Zero mass and a collapsed
projection are permitted when the four product identities still hold. -/
namespace PairTest
noncomputable section

structure Stick where
  x : ℝ
  y : ℝ
  X : ℝ
  Y : ℝ
  s : Bool
  d : Bool
  w : ℝ
  jx : ℝ
  jy : ℝ
  js : ℝ
  jd : ℝ

structure Balanced (p : Stick) : Prop where
  pos : 0 ≤ p.w
  x : (p.X-p.x)*p.jx = p.w
  y : (p.Y-p.y)*p.jy = p.w
  s : ((p.X+p.Y)-(p.x+p.y))*p.js = p.w
  d : ((p.X-p.Y)-(p.x-p.y))*p.jd = p.w

def bill (F : Values) (p : Stick) :=
  (F .x p.x-F .x p.X)*p.jx + (F .y p.y-F .y p.Y)*p.jy +
  (F (side p.s) (p.x+p.y)-F (side p.s) (p.X+p.Y))*p.js +
  (F (side p.d) (p.x-p.y)-F (side p.d) (p.X-p.Y))*p.jd

def quota (e : Shape) (F : Values) :=
  (F .x 0 - F .x 1) + (F .y 0 - F .y 1) +
  (F .left e.a - F .left e.b) + (F .right e.c - F .right e.d)

def collect (xs : List Stick) (F : Values) := (xs.map (bill F)).sum
def sound (xs : List Stick) := ∀ p ∈ xs, Balanced p
def Meets (xs : List Stick) (e : Shape) (F : Values) := collect xs F = quota e F

def realize (g : Grid) (e : Shape) (a : Edge) (q : ℝ) : Stick :=
  ⟨atSite g e a.x,atSite g e a.y,atSite g e a.X,atSite g e a.Y,a.s,a.d,q/g.n,
    q/(a.X.val e - a.x.val e), q/(a.Y.val e - a.y.val e),
    q/((a.X.val e+a.Y.val e)-(a.x.val e+a.y.val e)),
    q/((a.X.val e-a.Y.val e)-(a.x.val e-a.y.val e))⟩

variable {g : Grid} {e : Shape} {n : ℕ}

theorem core_bill (g : Grid) (e : Shape) (F : Values) (a : Edge) (q : ℝ) :
    bill F (realize g e a q) = tally g e F a.moves * q := by
  simp only [bill,realize,tally,Edge.moves,Move.cost,aval_add,aval_sub,site_add,site_sub]
  ring

def core (s : Scheme g e n) := List.ofFn fun i => realize g e (s.edge i) (s.w i)

theorem core_sound (s : Scheme g e n) : sound (core s) := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  let a := s.edge i
  have hx : a.X.val e - a.x.val e ≠ 0 :=
    s.live i ⟨.x,a.x,a.X,.step⟩ (by simp [Edge.moves,a])
  have hy : a.Y.val e - a.y.val e ≠ 0 :=
    s.live i ⟨.y,a.y,a.Y,.step⟩ (by simp [Edge.moves,a])
  have hs := s.live i ⟨side a.s,a.x.add a.y,a.X.add a.Y,.step⟩ (by simp [Edge.moves,a])
  have hd := s.live i ⟨side a.d,a.x.sub a.y,a.X.sub a.Y,.step⟩ (by simp [Edge.moves,a])
  simp only [aval_add,aval_sub] at hs hd
  have one (b : ℝ) (hb : b ≠ 0) : b / g.n * (s.w i/b) = s.w i/g.n := by
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ hb]
  change Balanced (realize g e a (s.w i))
  constructor
  · exact (div_pos (s.pos i) s.ok.npos).le
  · simp only [realize,atSite,← sub_div]; exact one _ hx
  · simp only [realize,atSite,← sub_div]; exact one _ hy
  · simp only [realize,atSite,← add_div,← sub_div]; exact one _ hs
  · simp only [realize,atSite,← sub_div]; exact one _ hd

theorem core_eq (s : Scheme g e n) (F : Values) (h : Drops g e F) :
    collect (core s) F = tally g e F g.goal := by
  rw [collect,core,List.map_ofFn,List.sum_ofFn]
  simpa only [Function.comp_apply,core_bill] using s.eqn F h

end
end PairTest
