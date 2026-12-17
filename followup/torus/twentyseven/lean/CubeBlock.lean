import CubeRing

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t : F}

variable {m : ℕ} {c s δ : F}

theorem interpolate (f : F → F) (x : F) :
    f x = (-(∑ t, f t))*x^2 + (f (-1)-f 1)*x + f 0 := by
  rw [fsum]
  rcases tri x with rfl|rfl|rfl <;> fring

structure Block (S : Board) (c δ : F) where
  p : F → Pt
  mem : ∀ y, p y ∈ cell S (c,δ)
  digit : ∀ y, B (p y).2 = y
  a : F
  b : F
  h : F
  nz : a ≠ 0
  eval : ∀ y, B (p y).1 = a*y^2+b*y+h

theorem low_coord (p : Pt) (c δ s : F) (e : base p = (c,δ)) :
    B (Z (some s) p) = B (R c - R s*R δ) + B p.1 - s*B p.2 := by
  have ep : base p = base (R c,R δ) := by simp [base] at e ⊢;exact e
  have g := diff_mid (some s) ep
  simp only [Z,z,mid,b_rep,mul_zero,sub_zero] at g
  simp only [Z]
  linear_combination g

theorem block_exists (h : Shape S m) (hy : Full S δ) (c : F) :
    Nonempty (Block S c δ) := by
  have v (y : F) : ∃ p, p ∈ cell S (c,δ) ∧ B p.2 = y := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (site S none (c,δ) y).card by
      rw [hy.singles h.toLarge];decide)
    exact ⟨p,in_box.mp hp⟩
  choose p hp dp using v
  let a := -(∑ y, B (p y).1)
  let b := B (p (-1)).1-B (p 1).1
  let k := B (p 0).1
  have ev (y) : B (p y).1 = a*y^2+b*y+k := interpolate (fun x => B (p x).1) y
  refine ⟨⟨p,hp,dp,a,b,k,?_,ev⟩⟩
  intro e
  have g (y : F) : p y ∈ site S (some b) (c,δ) (B (R c-R b*R δ)+k) := by
    refine in_box.mpr ⟨hp y,?_⟩
    rw [low_coord _ _ _ _ (in_box.mp (hp y)).2,dp,ev,e]
    ring
  have ne : Function.Injective p := fun x y r => by
    have v := congrArg (fun z : Pt => B z.2) r
    simpa only [dp] using v
  have t := triple (g 0) (g 1) (g (-1)) (ne.ne (by decide)) (ne.ne (by decide)) (ne.ne neg_ne)
  have w := h.noThree (c-b*δ) b (c,δ) (by simp [z]) (B (R c-R b*R δ)+k)
  omega

abbrev RowData (S : Board) (δ : F) := ∀ c, Block S c δ

namespace Block
variable (A : Block S c δ)

theorem inS (y : F) : A.p y ∈ S := (in_box.mp (A.mem y)).1
theorem base_p (y : F) : base (A.p y) = (c,δ) := (in_box.mp (A.mem y)).2
theorem inj : Function.Injective A.p := by
  intro y z h
  have e := congrArg (fun p : Pt => B p.2) h
  simpa only [A.digit] using e
def flip : Block (S.image flipX) (-c) δ where
  p y := flipX (A.p y)
  mem y := by
    refine in_box.mpr ⟨mem_image_of_mem _ (A.inS y),?_⟩
    have h := A.base_p y
    simp only [base,Prod.mk.injEq] at h
    simp [base,flipX,h.1,h.2]
  digit := A.digit
  a := -A.a
  b := -A.b
  h := -A.h
  nz := neg_ne_zero.mpr A.nz
  eval y := by
    have e (x : ℤ) : B (-x) = -B x := by
      have w := split_low x
      have v := split_low (-x)
      rw [Int.cast_neg,r_neg] at v
      have k : tail (-x) = -tail x := by omega
      simp only [B,k,Int.cast_neg]
    simp only [flipX,e,A.eval]
    ring

def X (y : F) : ℤ := tail (A.p y).1
def Y (y : F) : ℤ := tail (A.p y).2
def VY (y : F) : F := B (A.Y y)
def g : F := -∑ y, A.VY y
def k : F := A.VY (-1) - A.VY 1
def w : F := A.VY 0
def H : F := A.h+A.a-A.a*A.b^2
def N : F := B (∑ y, A.X y)
def P : F := A.N-A.H

theorem poly (y : F) : A.VY y = A.g*y^2+A.k*y+A.w := interpolate A.VY y
theorem cast_X (y : F) : (A.X y:F) = A.a*y^2+A.b*y+A.h := A.eval y
theorem cast_Y (y : F) : (A.Y y:F) = y := A.digit y
theorem y_split (y : F) : (A.Y y:D) = I y + E (A.VY y) := by
  rw [e_split (A.Y y),A.cast_Y]
  rfl
theorem y_full (y : F) : ((A.p y).2 : D) = I δ + E y := by
  have a : ((A.p y).2:F) = δ := congrArg Prod.snd (A.base_p y)
  rw [e_split,a,A.digit]
theorem sum_x : ∑ y, (A.X y : D) = -I A.a + E A.N := by
  have h : (↑(∑ y, A.X y) : F) = -A.a := by
    rw [fsum]
    simp only [Int.cast_add,A.cast_X]
    fring
  rw [← Int.cast_sum,e_split,h,i_neg]
  rfl
theorem sum_y : ∑ y, (A.Y y : D) = -E A.g := by
  simp_rw [A.y_split]
  rw [sum_add_distrib,i_sum,zero_add,e_sum]
  simp [g]
theorem sum_full_y : (∑ y, ((A.p y).2:D)) = E δ := by
  simp_rw [A.y_full]
  rw [sum_add_distrib,e_sum,sumF,map_zero,add_zero,sum_const,card_univ,fCard,nsmul_eq_mul,
    Nat.cast_ofNat,e3]

def doubleZ (s : F) : F := A.H-A.a*A.b*s-A.a*s^2
def middle (s : F) : F := A.a*(A.b-s)
def plus (s : F) : F := A.middle s+1
def minus (s : F) : F := A.middle s-1
def offset (c δ s : F) : F := B (R c - R s * R δ)
def dblZ (s : F) : F := offset (c:=c) (δ:=δ) s + A.doubleZ s

theorem values (s v : F) :
    B (Z (some s) (A.p (A.middle s+v))) = A.dblZ s + A.a*(v^2-1) := by
  rw [low_coord _ _ _ _ (A.base_p _),A.eval,A.digit]
  unfold dblZ doubleZ H middle offset
  have x := sq_one _ A.nz
  linear_combination (norm := fring) (A.a*(A.b-s)^2 + 2*v*(A.b-s))*x

theorem centre (s : F) :
    B (Z (some s) (A.p (A.middle s))) = A.dblZ s-A.a := by
  simpa [sub_eq_add_neg] using A.values s 0
theorem plus_z (s : F) :
    B (Z (some s) (A.p (A.plus s))) = A.dblZ s := by
  simpa [plus] using A.values s 1
theorem minus_z (s : F) :
    B (Z (some s) (A.p (A.minus s))) = A.dblZ s := by
  simpa [minus,sub_eq_add_neg] using A.values s (-1)
theorem both (s : F) : A.p (A.plus s) ≠ A.p (A.minus s) := by
  apply A.inj.ne
  simp only [plus,minus,sub_eq_add_neg,ne_eq,add_right_inj]
  exact neg_ne

end Block

end Cube27
