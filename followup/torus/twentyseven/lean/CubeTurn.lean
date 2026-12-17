import CubePattern

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

def turn (d : J) (y : F) (p : Pt) : Pt := (U d p,Z d p-R y)
theorem turn_inj (d : J) (y : F) : Function.Injective (turn d y) := by
  intro p q e
  simp only [turn,Prod.mk.injEq,sub_left_inj] at e
  cases d with
  | none => exact Prod.ext e.1 e.2
  | some s =>
    simp only [U,Z] at e
    exact Prod.ext (by rw [e.1] at e;exact sub_left_inj.mp e.2) e.1

theorem rot_on {v w : ℤ} (g : On 27 27 (turn d y p) v w (turn d y q)) :
    match d with
    | none => On 27 27 p v w q
    | some s => On 27 27 p (w+R s*v) v q := by
  obtain ⟨t,hx,hy⟩ := g
  cases d with
  | none =>
    simp only [turn,U,Z,sub_sub_sub_cancel_right] at hx hy
    exact ⟨t,hx,hy⟩
  | some s =>
    simp only [turn,U,Z,sub_sub_sub_cancel_right] at hx hy
    refine ⟨t,?_,hx⟩
    convert hy.add (hx.mul_left (R s)) using 1 <;> ring

theorem turn_line (h : Line 27 27 (turn d y p) (turn d y q) (turn d y r)) :
    Line 27 27 p q r := by
  obtain ⟨v,w,k,l⟩ := h
  have i := rot_on k
  have j := rot_on l
  cases d with
  | none => exact ⟨v,w,i,j⟩
  | some s => exact ⟨w+R s*v,v,i,j⟩
theorem move {f : Pt → Pt} (h : Large S) (e : Function.Injective f)
    (lift : ∀ {p q r}, Line 27 27 (f p) (f q) (f r) → Line 27 27 p q r) :
    Large (S.image f) := by
  constructor
  · intro p hp q hq r hr pq pr qr g
    obtain ⟨p,h₁,rfl⟩ := mem_image.mp hp
    obtain ⟨q,h₂,rfl⟩ := mem_image.mp hq
    obtain ⟨r,h₃,rfl⟩ := mem_image.mp hr
    exact h.cap _ h₁ _ h₂ _ h₃ (ne_of_apply_ne _ pq) (ne_of_apply_ne _ pr)
      (ne_of_apply_ne _ qr) (lift g)
  · rw [card_image_of_injective _ e]
    exact h.big

def flipY (p : Pt) : Pt := (p.1,-p.2)
def flipX (p : Pt) : Pt := (-p.1,p.2)
theorem flipY_inj : Function.Injective flipY := by
  intro p q e
  simpa [flipY,Prod.ext_iff] using e
theorem flipX_inj : Function.Injective flipX := by
  intro p q e
  simpa [flipX,Prod.ext_iff] using e

theorem flipY_large (h : Large S) : Large (S.image flipY) := by
  apply move h flipY_inj
  rintro p q r ⟨v,w,⟨i,hx,hy⟩,j,kx,ky⟩
  refine ⟨v,-w,⟨i,hx,?_⟩,j,kx,?_⟩
  · convert hy.neg using 1 <;> (try simp only [flipY,flipX]) <;> ring
  · convert ky.neg using 1 <;> (try simp only [flipY,flipX]) <;> ring
theorem flipX_large (h : Large S) : Large (S.image flipX) := by
  apply move h flipX_inj
  rintro p q r ⟨v,w,⟨i,hx,hy⟩,j,kx,ky⟩
  refine ⟨-v,w,⟨i,?_,hy⟩,j,?_,ky⟩
  · convert hx.neg using 1 <;> (try simp only [flipY,flipX]) <;> ring
  · convert kx.neg using 1 <;> (try simp only [flipY,flipX]) <;> ring

theorem card_move {f : Pt → Pt} (e : Function.Injective f)
    (he : ∀ p, base (f p) = a ↔ base p = b) :
    (cell (S.image f) a).card = (cell S b).card := by
  have h : cell (S.image f) a = (cell S b).image f := by
    ext p
    constructor
    · intro g
      obtain ⟨h,k⟩ := in_box.mp g
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨q,in_box.mpr ⟨hq,(he q).mp k⟩,rfl⟩
    · intro g
      obtain ⟨q,hq,rfl⟩ := mem_image.mp g
      exact in_box.mpr ⟨mem_image_of_mem f (in_box.mp hq).1,(he q).mpr (in_box.mp hq).2⟩
  rw [h,card_image_of_injective _ e]

theorem cell_flipY (S : Board) (x y : F) :
    (cell (S.image flipY) (x,y)).card = (cell S (x,-y)).card := by
  apply card_move flipY_inj
  intro p
  simp [base,flipY,neg_eq_iff_eq_neg]
theorem cell_flipX (S : Board) (x y : F) :
    (cell (S.image flipX) (x,y)).card = (cell S (-x,y)).card := by
  apply card_move flipX_inj
  intro p
  simp [base,flipX,neg_eq_iff_eq_neg]

abbrev row (S : Board) (y : F) := strip S none (0,y)
def Full (S : Board) (y : F) : Prop := ∀ c, (cell S (c,y)).card = 3

theorem row_sum (S : Board) (y : F) : ∑ c, (cell S (c,y)).card = (row S y).card := by
  have k (c : F) : box (row S y) (fun p => u none (base p)) c = cell S (c,y) :=
    strip_cut S none (0,y) (c,y) rfl
  simp_rw [← k]
  exact box_sum _ _

theorem all_rows (S : Board) : (row S 0).card+(row S 1).card+(row S (-1)).card = S.card := by
  have t := box_sum S (fun p => z none (base p))
  rw [fsum] at t
  exact t

theorem row_full (h : Large S) (e : (row S y).card = 9) : Full S y := by
  intro c
  have t := row_sum S y
  rw [fsum] at t
  have i := h.max (0,y)
  have j := h.max (1,y)
  have k := h.max (-1,y)
  rcases tri c with rfl|rfl|rfl <;> omega

theorem turn_full (h : Large S) : ∃ S' : Board, Large S' ∧ Full S' 0 := by
  obtain ⟨a,ha⟩ := peak_exists S
  obtain ⟨d,hd⟩ := (pattern h ha).full
  let f := turn d (z d a)
  have hf := turn_inj d (z d a)
  have l := move h hf turn_line
  refine ⟨S.image f,l,row_full l ?_⟩
  have e : row (S.image f) 0 = (strip S d a).image f := by
    ext q
    have k (p : Pt) : z none (base (f p)) = z none (0,0) ↔ z d (base p) = z d a := by
      change (↑(Z d p - R (z d a)) : F) = 0 ↔ _
      rw [Int.cast_sub,cast_Z,r_cast,sub_eq_zero]
    constructor
    · intro g
      obtain ⟨g,r⟩ := in_box.mp g
      obtain ⟨p,hp,rfl⟩ := mem_image.mp g
      exact mem_image.mpr ⟨p,in_box.mpr ⟨hp,(k p).mp r⟩,rfl⟩
    · intro g
      obtain ⟨p,hp,rfl⟩ := mem_image.mp g
      exact in_box.mpr ⟨mem_image_of_mem _ (in_box.mp hp).1,(k p).mpr (in_box.mp hp).2⟩
  rw [e,card_image_of_injective _ hf]
  exact hd

end Cube27
