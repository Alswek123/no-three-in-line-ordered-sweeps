import SplitCode

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! Concrete encoding of a three-point set. Only the longer fraction
has to be in lowest terms. The other pair absorbs the common scale. -/

structure Shape where
  origin : Site
  primary : Fr
  other : Fr
  mode : ℕ

/-- Two signs of the smaller coordinate, two charts. -/
def vector (q : ℕ) (v : Fr) : Site :=
  let a := if q%2 = 0 then (v.1:ℤ) else -(v.1:ℤ)
  if q%4 < 2 then (v.2,a) else (a,v.2)

def orient (q : ℕ) (a b : Fr) := if q < 8 then a else b
def along (q : ℕ) (a b : Fr) := if q < 8 then b else a

def off (a b : Fr) (q i : ℕ) : Site :=
  let v := vector q (orient q a b)
  let u := along q a b
  let m := if q%8 < 4 then u.1 else u.2-u.1
  let k := if i = 0 then 0 else if i = 1 then m else u.2
  move 0 v ↑k

def points (S : Shape) : Board :=
  (range 3).image fun i => S.origin + off S.primary S.other S.mode i

def valid (n B L : ℕ) (S : Shape) : Prop :=
  S.mode < 16 ∧ B ≤ S.primary.2 ∧ S.primary.2 < 2^L ∧
  S.primary.1 ≤ S.primary.2 ∧ Nat.Coprime S.primary.1 S.primary.2 ∧
  0 < S.other.1 ∧ S.other.1 ≤ S.other.2 ∧ S.primary.2*S.other.2 ≤ n

def anchor (x : Site) (S : Shape) : ℕ :=
  if h : x ∈ points S then (mem_image.mp h).choose else 0

theorem anchor_rule {x : Site} {S : Shape} (h : x ∈ points S) :
    anchor x S < 3 ∧ S.origin + off S.primary S.other S.mode (anchor x S) = x := by
  unfold anchor
  rw [dif_pos h]
  obtain ⟨a,b⟩ := (mem_image.mp h).choose_spec
  exact ⟨mem_range.mp a,b⟩

def short (x : Site) (S : Shape) : Tail :=
  (S.mode+16*anchor x S,S.other.1-1,S.other.2-1)

def readShape (x : Site) (q : Fr) (w : Tail) : Shape :=
  let b := (w.2.1+1,w.2.2+1)
  let m := w.1%16
  let i := w.1/16
  ⟨x - off q b m i,q,b,m⟩

variable {n B L : ℕ}

theorem read_back {x : Site} {S : Shape} (h : x ∈ points S) (hv : valid n B L S) :
    readShape x S.primary (short x S) = S := by
  obtain ⟨_,p⟩ := anchor_rule h
  obtain ⟨hm,_,_,_,_,hl,hu,_⟩ := hv
  have h₁ : (S.mode + 16*anchor x S)%16 = S.mode := by omega
  have h₂ : (S.mode + 16*anchor x S)/16 = anchor x S := by omega
  have h₃ : (S.other.1-1+1,S.other.2-1+1) = S.other := Prod.ext (by dsimp; omega) (by dsimp; omega)
  unfold readShape short
  dsimp only
  rw [h₁,h₂,h₃,← eq_sub_iff_add_eq.mpr p]

theorem short_mem {x : Site} {S : Shape} (h : x ∈ points S) (hv : valid n B L S)
    {H : ℕ} (hp : 0 < H) (he : H ≤ S.primary.2) : short x S ∈ words n H := by
  obtain ⟨ha,_⟩ := anchor_rule h
  obtain ⟨hm,_,_,_,_,hl,hu,hk⟩ := hv
  have h₀ : S.other.2 ≤ n/H := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ he).trans hk
  simp only [short, words, mem_product, mem_range]
  omega

def cross (u v : Site) := u.1*v.2-u.2*v.1

theorem lies (S : Shape) {x y z : Site}
    (hx : x ∈ points S) (hy : y ∈ points S) (hz : z ∈ points S) :
    cross (y-x) (z-x) = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  simp only [add_sub_add_left_eq_sub,cross, Prod.fst_sub, Prod.snd_sub, off, move,
    Prod.fst_zero, Prod.snd_zero,zero_add]
  ring

def shapeEncoding (A : Board) (F : Catalog) (hA : A.card ≤ n*n)
    (hF : ∀ T ∈ F, T ⊆ A ∧ T.card = 3)
    (dec : Board → Shape)
    (h : ∀ T ∈ F, points (dec T) = T ∧ valid n B L (dec T)) : Encoding n B L where
  grid := A
  triples := F
  grid_card := hA
  shape := hF
  fr T := (dec T).primary
  aux x T := short x (dec T)
  height T ht := ⟨(h T ht).2.2.1,(h T ht).2.2.2.1⟩
  reduced T ht := ⟨(h T ht).2.2.2.2.1,(h T ht).2.2.2.2.2.1⟩
  words_mem T ht x hx _ hp he :=
    short_mem (by rw [(h T ht).1]; exact hx) (h T ht).2 hp he
  recovers x T U ht hu htx hux hw he := by
    have a := read_back (x:=x) (by rw [(h T ht).1]; exact htx) (h T ht).2
    have b := read_back (x:=x) (by rw [(h U hu).1]; exact hux) (h U hu).2
    rw [hw,he,b] at a
    exact (h T ht).1.symm.trans ((congrArg points a.symm).trans (h U hu).1)

end Layers
end Reveal
