import PairEnds
import PairValid

namespace PairTest
noncomputable section

def Aff.val (e : Shape) (f : Aff) : ℝ := f.m + (f.a*e.a+(f.b*e.b+(f.c*e.c+f.d*e.d)))
def atSite (g : Grid) (e : Shape) (p : Aff) := p.val e / g.n

variable {s : Band} {e : Shape} {z : ℝ} {g : Grid}
@[simp] theorem aval_add (p q : Aff) :
    (p.add q).val e = p.val e + q.val e := by
  simp only [Aff.val,Aff.add,Int.cast_add]
  ring
@[simp] theorem aval_sub (p q : Aff) :
    (p.sub q).val e = p.val e - q.val e := by
  simp only [Aff.val,Aff.sub,Int.cast_sub]
  ring
@[simp] theorem site_add (p q : Aff) :
    atSite g e (p.add q) = atSite g e p + atSite g e q := by
  simp only [atSite,aval_add,add_div]
@[simp] theorem site_sub (p q : Aff) :
    atSite g e (p.sub q) = atSite g e p - atSite g e q := by
  simp only [atSite,aval_sub,sub_div]

theorem Encloses.affine (h : Encloses s e z) (f : Aff) :
    Holds z (f.atBox (ends s)) (f.val e) := by
  simpa only [mul_one,Aff.atBox,Aff.val] using
    ((holds_one z).times f.m).plus ((h.a.times f.a).plus
      ((h.b.times f.b).plus ((h.c.times f.c).plus (h.d.times f.d))))

structure FrameOK (g : Grid) : Prop where
  pos : 0 < g.k
  count : g.keys.length = g.edges.length
  bound : g.edges.length + (if g.patch then 3 else 0) ≤ 30
  targets : ∀ m ∈ g.goal, g.covers m
  col : ∀ x ∈ g.edges, ∀ m ∈ x.moves, g.covers m

theorem frame_ok (h : g.ok = true) : FrameOK g := by
  simp only [Grid.ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,h.1.2,h.2⟩

theorem FrameOK.npos (h : FrameOK g) : 0 < (g.n:ℝ) := by
  unfold Grid.n
  have p := h.pos
  positivity

def auxA (g : Grid) (e : Shape) := atSite g e g.j
def auxB (g : Grid) (e : Shape) := atSite g e g.l
def startX (g : Grid) (e : Shape) := if g.patch then cornerX e+2*len e else 0
def endY (g : Grid) (e : Shape) := if g.patch then 1-2*len e else 1

structure Sites (g : Grid) (e : Shape) : Prop where
  z : atSite g e az = 0
  o : atSite g e g.o = 1
  a : atSite g e g.a = e.a
  b : atSite g e g.b = e.b
  c : atSite g e g.c = e.c
  d : atSite g e g.d = e.d
  t : atSite g e g.t = len e
  u : atSite g e g.u = cornerX e
  v : atSite g e g.v = cornerY e
  two : atSite g e g.two = 2*len e
  x : atSite g e g.x0 = startX g e
  y : atSite g e g.y1 = endY g e

theorem sites (e : Shape) (h : FrameOK g) : Sites g e := by
  have q := h.npos.ne'
  have mul (x : ℝ) : (g.n:ℝ)*x/g.n=x := by field_simp
  have a : atSite g e g.a = e.a := by simpa [atSite,Grid.a,Aff.val] using mul e.a
  have c : atSite g e g.c = e.c := by simpa [atSite,Grid.c,Aff.val] using mul e.c
  have o : atSite g e g.o = 1 := by simp [atSite,Grid.o,Aff.val,q]
  have z : atSite g e az = 0 := by simp [atSite,az,Aff.val]
  have t : atSite g e g.t = len e := by
    apply (div_eq_iff q).mpr
    simp only [Grid.t,Aff.val,Int.cast_neg,Int.cast_zero,len,Grid.n,Int.cast_mul,Int.cast_ofNat]
    ring
  have u : atSite g e g.u = cornerX e := by simp [Grid.u,o,a,t,cornerX]
  have tw : atSite g e g.two = 2*len e := by simp [Grid.two,t,two_mul]
  refine ⟨z,o,a,?_,c,?_,t,u,?_,tw,?_,?_⟩
  · simpa [atSite,Grid.b,Aff.val] using mul e.b
  · simpa [atSite,Grid.d,Aff.val] using mul e.d
  · simp [Grid.v,u,c,cornerY]
  · unfold Grid.x0 startX; split <;> simp [u,tw,z]
  · unfold Grid.y1 endY; split <;> simp [o,tw]

def Extra (s : Band) : Prop := 0 < low s.vb ∧ 0 < low (neg (ends s).c) ∧
      0 < low (plus s.ub s.vb) ∧ 100*(s.a+s.b) ≤ 12*P

structure Regular (g : Grid) (s : Band) : Prop where
  lo : positive ((g.j.sub g.c).atBox (ends s)) = true
  mid : positive ((g.l.sub g.j).atBox (ends s)) = true
  hi : positive ((g.d.sub g.l).atBox (ends s)) = true
  y : positive (g.y1.atBox (ends s)) = true
  patch : g.patch = true → Extra s
  normal : ∀ x ∈ g.edges, ∀ m ∈ x.moves, m.regular s = true

theorem regular_ok (h : g.regular s = true) : Regular g s := by
  simp only [Grid.regular,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,p⟩,q⟩ := h
  exact ⟨a,b,c,d,fun k => by rw [if_pos k] at p; unfold Extra; exact of_decide_eq_true p,q⟩

theorem sign_site (h : FrameOK g) (k : Encloses s e z) (p : Aff)
    (hp : positive (p.atBox (ends s)) = true) : 0 < atSite g e p :=
  div_pos ((k.affine p).pos k.unit (of_decide_eq_true hp)) h.npos

theorem Regular.order (h : Regular g s) (f : FrameOK g) (k : Encloses s e z) :
    e.c < auxA g e ∧ auxA g e < auxB g e ∧ auxB g e < e.d ∧ 0 < endY g e := by
  have a := sites e f
  have x := sign_site f k _ h.lo
  have y := sign_site f k _ h.mid
  have u := sign_site f k _ h.hi
  have v := sign_site f k _ h.y
  simp only [site_sub,a.c,a.d,a.y,sub_pos] at x y u v
  exact ⟨x,y,u,v⟩

theorem Regular.short (h : Regular g s) (ok : s.check = true) (k : Encloses s e z) (hp : g.patch = true) :
    len e ≤ 12/100 := by
  have u := (h.patch hp).2.2.2
  have hz := (abs_le.mp k.unit).2
  have hu : (100:ℝ)*((s.a:ℝ)+s.b) ≤ 12*(P:ℝ) := by exact_mod_cast u
  have hs : 0 ≤ (s.b:ℝ) := by exact_mod_cast (of_decide_eq_true ok).1
  apply le_of_mul_le_mul_left _ ppos
  linarith only [mul_le_mul_of_nonneg_left hz hs,hu,k.time]

end
end PairTest
