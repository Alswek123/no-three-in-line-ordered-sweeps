import MaxBoard
import Mathlib.Algebra.Field.ZMod

namespace MCap
open Finset
noncomputable section

structure Good (p q m : ℕ) : Prop where
  prime : p.Prime
  mp : 0 < m
  thin : 100*m ≤ p
  qlo : p ≤ 2*q
  qhi : q < p

variable {p q m : ℕ}

lemma Good.qpos (h : Good p q m) : 0 < q := by have := h.prime.pos; have := h.qlo; omega

lemma cast_inj {x y : ℕ} (hx : x < p) (hy : y < p)
    (e : (x:ZMod p) = (y:ZMod p)) : x = y := by
  have u := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at u

lemma Good.unit (h : Good p q m) : (q:ZMod p) ≠ 0 := by
  intro e
  exact h.qpos.ne' (cast_inj h.qhi h.prime.pos (by rw [e,Nat.cast_zero]))

lemma Good.perm (h : Good p q m) {x y : ℕ} (hx : x < p) (hy : y < p)
    (e : q*x%p = q*y%p) : x = y := by
  letI : Fact p.Prime := ⟨h.prime⟩
  have f := congrArg (fun i : ℕ => (i:ZMod p)) e
  simp only [ZMod.natCast_mod,Nat.cast_mul] at f
  exact cast_inj hx hy (mul_left_cancel₀ h.unit f)

def zoom (a : ℤ) (x : Pt) : Pt := (a*x.1,a*x.2)
def para (q : ℕ) (t : ℤ) : Pt := (q*t,t^2)
def lastPt (p x : ℕ) : Pt := (x,(x^2%p:ℕ))
def liftR (p m t r : ℕ) : ℤ := r + if t < m then (p:ℤ) else -(p:ℤ)

@[ext] structure Label where
  t : ℕ
  r : ℕ
  x : ℕ
  deriving DecidableEq

def Valid (p q m : ℕ) (i : Label) : Prop :=
  i.t < 2*m ∧ 8*m ≤ i.r ∧ 2*i.r+16*m ≤ p ∧ i.x < p ∧
    3*m ≤ q*i.x%p ∧ q*i.x%p < 4*m

def labels (p q m : ℕ) : Finset Label := by
  classical
  exact (((range (2*m)) ×ˢ (range p ×ˢ range p)).image
    (fun a => (⟨a.1,a.2.1,a.2.2⟩ : Label))).filter (Valid p q m)

lemma mem_labels (i : Label) : i ∈ labels p q m ↔ Valid p q m i := by
  classical
  rw [labels,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  refine mem_image.mpr ⟨(i.t,i.r,i.x),?_,rfl⟩
  obtain ⟨ht,_,hr,hx,_⟩ := h
  simp only [mem_product,mem_range]
  exact ⟨ht,by omega,hx⟩

lemma labels_card (p q m : ℕ) : (labels p q m).card ≤ 2*m*p^2 := by
  classical
  unfold labels
  exact (card_filter_le _ _).trans (card_image_le.trans (by simp [sq]))

def centre (p q m : ℕ) (i : Label) : Pt :=
  para q (liftR p m i.t i.r) + zoom p (lastPt p i.x)

def offset (p q m : ℕ) (i : Label) : Pt :=
  para q i.t + zoom p (centre p q m i)

def site (p q m : ℕ) (A : ℕ → Pt) (i : Label) : Pt :=
  offset p q m i + zoom p (A i.t)

def code (p q : ℕ) (i j : Label) : ℕ :=
  if i.t ≠ j.t then i.t+j.t else if i.r ≠ j.r then i.r+j.r
    else q*i.x%p + q*j.x%p

lemma code_lt (h : Good p q m) {i j : Label} (hi : Valid p q m i) (hj : Valid p q m j) :
    code p q i j < p := by
  obtain ⟨_,mp,thin,_⟩ := h
  unfold Valid at hi hj
  unfold code
  split_ifs <;> omega

lemma code_cases {i j : Label} :
    (i.t ≠ j.t ∧ code p q i j = i.t + j.t) ∨
    (i.t = j.t ∧ i.r ≠ j.r ∧ code p q i j = i.r + j.r) ∨
    (i.t = j.t ∧ i.r = j.r ∧ code p q i j = q*i.x%p + q*j.x%p) := by
  unfold code
  split_ifs <;> simp_all

set_option maxHeartbeats 1000000 in
lemma code_triple (h : Good p q m) {i j k : Label}
    (hi : Valid p q m i) (hj : Valid p q m j) (hk : Valid p q m k)
    (jk : j ≠ k) (e : code p q i j = code p q i k)
    (f : code p q j i = code p q j k) : False := by
  have mp := h.mp
  have e' : code p q i j = code p q j i := by
    unfold code
    split_ifs <;> omega
  unfold Valid at hi hj hk
  have ij := code_cases (p:=p) (q:=q) (i:=i) (j:=j)
  have ik := code_cases (p:=p) (q:=q) (i:=i) (j:=k)
  have bc := code_cases (p:=p) (q:=q) (i:=j) (j:=k)
  have all : j.t = k.t ∧ j.r = k.r ∧ q*j.x%p = q*k.x%p := by omega
  exact jk (Label.ext all.1 all.2.1 (h.perm hj.2.2.2.1 hk.2.2.2.1 all.2.2))

end
end MCap
