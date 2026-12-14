import Lower

namespace Board
noncomputable section

/-- Unnormalized prices with unit curvature. The letter l is the axis of the parabola. -/
structure Profile where
  p : ℝ
  h : ℝ
  g : ℝ
  l : ℝ
  bp : 0.211 ≤ p ∧ p ≤ 0.212
  bh : 0.063 ≤ h ∧ h ≤ 0.064
  bg : 0.724 ≤ g ∧ g ≤ 0.725
  bl : 0.775 ≤ l ∧ l ≤ 0.820


namespace Profile
variable (u : Profile)

def balanced : Prop := (1-2*u.h-u.l)^2 - (u.g-u.l)^2 = u.h^2/4

def c := (1+u.p)/2-u.h
def d := (1+u.p)/2+u.h
def e := u.p-u.h/2
def f := u.p+u.h/2
def j := 1-2*u.h-u.l
def base := (u.c-u.p)*(2*u.l-u.c-u.p)
def lineP (x : ℝ) := u.base+(u.l-u.p)*(x-u.c)
def leftP (x : ℝ) := u.lineP x - (x-u.c)*(x-u.c+u.j)
def rightP (x : ℝ) := u.lineP x - (u.d-x)*(u.d-x+u.j)
def rawQ (x : ℝ) := ((x-u.l)^2-(u.g-u.l)^2)/2
def lineQ (x : ℝ) := u.rawQ u.p + u.h^2/8 + (u.p-u.l)*(x-u.p)
def target := 2*u.base + 2*u.h*(u.l-u.p) + u.lineQ u.p

def priceP (x : ℝ) :=
  max 0 (u.lineP x - min (x-u.c) 0 * (min (x-u.c) 0 + u.j) -
    min (u.d-x) 0 * (min (u.d-x) 0 + u.j))
def priceQ (x : ℝ) := max (max 0 (u.lineQ x)) (u.rawQ (min x u.l))

theorem contP : Continuous u.priceP := by unfold priceP lineP; fun_prop
theorem contQ : Continuous u.priceQ := by unfold priceQ lineQ rawQ; fun_prop
theorem posP (x : ℝ) : 0 ≤ u.priceP x := le_max_left _ _
theorem posQ (x : ℝ) : 0 ≤ u.priceQ x := le_trans (le_max_left _ _) (le_max_left _ _)
theorem cd : u.c ≤ u.d := by unfold c d; linarith [u.bh.1]
theorem pj : 0 < u.j := by unfold j; linarith [u.bh.2,u.bl.2]
theorem pl : u.p < u.l := by linarith [u.bp.2,u.bl.1]

theorem lp (x : ℝ) : u.leftP x = (x-u.p)*(2*u.l-x-u.p) := by
  unfold leftP lineP base c j
  ring

theorem posBase : 0 < u.base := by
  unfold base c
  apply mul_pos <;> linarith [u.bp.2,u.bl.1,u.bh.1,u.bh.2]

theorem rq (x : ℝ) : u.rawQ x = (u.g-x)*(2*u.l-u.g-x)/2 := by
  unfold rawQ
  ring

theorem posTarget : 0 < u.target := by
  have q : 0 ≤ u.rawQ u.p := by
    rw [rq]
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg <;> linarith [u.bp.2,u.bl.1,u.bg.1,u.bg.2]
  have pos := mul_pos (show 0 < u.h by linarith [u.bh.1]) (sub_pos.mpr u.pl)
  unfold target lineQ
  linarith [u.posBase,sq_nonneg u.h]

theorem left (x : ℝ) (hx : x ≤ u.c) : u.priceP x = max 0 (u.leftP x) := by
  unfold priceP leftP
  rw [min_eq_left (sub_nonpos.mpr hx), min_eq_right (sub_nonneg.mpr (hx.trans u.cd)), zero_mul, sub_zero]

theorem middleP (x : ℝ) (hx : u.c ≤ x) (hy : x ≤ u.d) : u.priceP x = u.lineP x := by
  have ha : 0 ≤ u.lineP x := add_nonneg u.posBase.le
    (mul_nonneg (sub_nonneg.mpr u.pl.le) (sub_nonneg.mpr hx))
  unfold priceP
  rw [min_eq_right (sub_nonneg.mpr hx), min_eq_right (sub_nonneg.mpr hy),
    zero_mul,sub_zero,sub_zero,max_eq_right ha]

theorem rp (x : ℝ) : u.rightP x = u.lineP u.d + (x-u.d)*(2-u.d-x) := by
  unfold rightP lineP d j
  ring

theorem right (x : ℝ) (hx : u.d ≤ x) : u.priceP x = max 0 (u.rightP x) := by
  unfold priceP rightP
  rw [min_eq_right (sub_nonneg.mpr (u.cd.trans hx)),min_eq_left (sub_nonpos.mpr hx),
    zero_mul,sub_zero]

theorem chord (x : ℝ) : u.lineQ x - u.rawQ x = (x-u.e)*(u.f-x)/2 := by
  unfold lineQ rawQ e f
  ring

theorem raw_le (x : ℝ) (hx : x ≤ 2*u.l-u.g) : u.rawQ x ≤ u.priceQ x := by
  by_cases h : x ≤ u.l
  · unfold priceQ
    rw [min_eq_left h]
    exact le_max_right _ _
  apply le_trans _ (u.posQ x)
  rw [rq]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (by linarith [u.bg.2,u.bl.1]) (by linarith)) (by norm_num)

theorem line_le (x : ℝ) : u.lineQ x ≤ u.priceQ x :=
  le_trans (le_max_right _ _) (le_max_left _ _)

def targetQ := u.target + ((1-2*u.h-u.l)^2 - (u.g-u.l)^2 - u.h^2/4)/2

theorem contact (x z : ℝ) : u.leftP x + u.rightP z + u.rawQ (x+z-1) + u.rawQ (1+x-z) =
    u.targetQ := by
  unfold targetQ leftP rightP target lineP lineQ rawQ c d j
  ring

theorem linear_contact (x z : ℝ) : u.lineP x + u.lineP z + u.lineQ (x+z-1) = u.target := by
  unfold target lineP lineQ c
  ring
end Profile
end
end Board
