import PairBand
import PairTiles

/-! A certificate covers a whole closed interval of parameters. -/
namespace PairTest
noncomputable section

abbrev Shape := Ends ℝ
def len (e : Shape) : ℝ := (e.b-e.a)/2
def cornerX (e : Shape) := 1+e.a-len e
def cornerY (e : Shape) := cornerX e-e.c

def bands (t d : ℝ) : Shape :=
  ⟨1/2-(1-t)*d-t,1/2-(1-t)*d+t,1/2+t*d-1+t,1/2+t*d+1-t⟩

theorem len_bands (t d : ℝ) : len (bands t d) = t := by simp [len,bands]

structure Encloses (s : Band) (e : Shape) (z : ℝ) : Prop where
  unit : |z| ≤ 1
  time : (P:ℝ)*len e = s.a + s.b*z
  t : Holds z s.t (len e)
  a : Holds z (ends s).a e.a
  b : Holds z (ends s).b e.b
  c : Holds z (ends s).c e.c
  d : Holds z (ends s).d e.d

variable {s : Band} {t d z : ℝ} {e : Shape}
theorem half_ok (z : ℝ) : Holds z half (1/2) := by
  norm_num [Holds,half,box,center,H,P]

theorem Match.prod (h : Match s t d z) (x y : Int) (q : ℝ)
    (he : (P:ℝ)*q = x+y*z) : Holds z (pairProd s x y) (q*d) := by
  let a := (P:ℝ)*d-fit s z
  have ha : |a| ≤ s.error := h.error
  have hb : |(s.v:ℝ)*z+a| ≤ |(s.v:ℝ)| + s.error :=
    (abs_add_le _ _).trans (add_le_add (abs_z h.unit _) ha)
  have hc : (H:ℝ)*(q*d)-center (pairProd s x y) z =
      (x:ℝ)*a + y*z*((s.v:ℝ)*z+a) := by
    rw [hpp,show (P:ℝ)*P*(q*d) = P*q*(P*d) by ring,he]
    simp only [pairProd,center,Int.cast_mul,Int.cast_add,a,fit]
    ring
  unfold Holds
  rw [hc]
  simp only [pairProd,Int.cast_add,Int.cast_mul,cast_ia]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul ((y:ℝ)*z)]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul (abs_z h.unit _) hb (abs_nonneg _) (abs_nonneg _))

theorem Match.encloses (h : Match s t d z) : Encloses s (bands t d) z := by
  have ht : Holds z s.t t := by
    unfold Holds
    simp only [Band.t,center,hpp,Int.cast_mul,Int.cast_zero]
    rw [mul_assoc,h.point]
    ring_nf
    simp
  have hx := (half_ok z).minus (h.prod (P-s.a) (-s.b) (1-t) (by
    rw [Int.cast_sub,Int.cast_neg]; linarith only [h.point]))
  have hy := (half_ok z).plus (h.prod s.a s.b t h.point)
  exact ⟨h.unit,by rw [len_bands]; exact h.point,by rw [len_bands]; exact ht,
    hx.minus ht,hx.plus ht,(hy.minus (holds_one z)).plus ht,(hy.plus (holds_one z)).minus ht⟩

theorem param_in {x : ℝ} {a b : Int} (hb : 0 ≤ b)
    (hl : (a:ℝ)-b ≤ x) (hu : x ≤ (a:ℝ)+b) :
    ∃ z : ℝ, |z| ≤ 1 ∧ x = a+b*z := by
  by_cases h : b = 0
  · subst b
    simp only [Int.cast_zero] at *
    exact ⟨0,by norm_num,by linarith⟩
  have hp : 0 < (b:ℝ) := by exact_mod_cast lt_of_le_of_ne hb (Ne.symm h)
  refine ⟨(x-a)/b,?_,by rw [mul_div_cancel₀ _ hp.ne']; ring⟩
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor <;> linarith

def Available (e : Shape) := ∃ (g : Grid) (p : Panel) (z : ℝ),
  g.ok = true ∧ g.test p = true ∧ Encloses p.band e z

theorem from_tiles {l u : Int} (ht : Tiled l u) (hd : 0 ≤ d)
    (hs : 12*t*(1-t)*(d^2-1) = 1)
    (hl : (l:ℝ) ≤ P*t) (hh : P*t ≤ (u:ℝ)) :
    Available (bands t d) := by
  induction ht with
  | one g p a b =>
    have hc : p.band.check = true := by
      simp only [Grid.test,Bool.and_eq_true] at b
      exact b.1.1.1
    rw [Panel.lo,Int.cast_sub] at hl
    rw [Panel.hi,Int.cast_add] at hh
    obtain ⟨z,hz,he⟩ := param_in (of_decide_eq_true hc).1 hl hh
    exact ⟨g,p,z,a,b,Match.encloses ⟨hc,hz,he,hd,hs⟩⟩
  | @join l m u _ _ a b =>
    rcases le_total (P*t) (m:ℝ) with h|h
    · exact a hl h
    · exact b h hh

theorem Encloses.cx (h : Encloses s e z) : Holds z s.ub (cornerX e) :=
  ((holds_one z).plus h.a).minus h.t

theorem Encloses.cy (h : Encloses s e z) : Holds z s.vb (cornerY e) := h.cx.minus h.c

end
end PairTest
