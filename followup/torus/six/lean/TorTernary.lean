import TorCounts
/-!
The plane over F₃ with multiplicities. Here X and Y may be arbitrary
functions on the sites. In particular we do not need an injectivity axiom.
-/
namespace TorusSix
open Finset

def slope (X Y : Pt → ℤ) (a : ℤ) (p : Pt) : ℤ := X p - a*Y p

def Pencils (S : Board) (X Y : Pt → ℤ) : Prop :=
  ∀ a i, (slice S (slope X Y a) 3 i).card ≤ 2

lemma pencil (X Y : Pt → ℤ) (p q : Pt) :
    Y q % 3 = Y p % 3 ∨ slope X Y 0 q % 3 = slope X Y 0 p % 3 ∨
    slope X Y 1 q % 3 = slope X Y 1 p % 3 ∨
    slope X Y (-1) q % 3 = slope X Y (-1) p % 3 := by
  simp only [slope,zero_mul,sub_zero,one_mul,neg_mul,sub_neg_eq_add]
  have small : ∀ x y u v : Fin 3, (↑y.val : ℤ) = v.val ∨ (↑x.val : ℤ) = u.val ∨
      (↑x.val - ↑y.val : ℤ)%3 = (↑u.val - ↑v.val : ℤ)%3 ∨
      (↑x.val + ↑y.val : ℤ)%3 = (↑u.val + ↑v.val : ℤ)%3 := by decide
  let f (x : ℤ) : Fin 3 := ⟨(x%3).toNat,by omega⟩
  have ef (x : ℤ) : ((f x).val : ℤ) = x%3 := by simp [f]; omega
  have h := small (f (X q)) (f (Y q)) (f (X p)) (f (Y p))
  simp only [ef] at h
  rw [Int.add_emod (X q), Int.add_emod (X p),Int.sub_emod (X q), Int.sub_emod (X p)]
  exact h

lemma slope_step {X Y : Pt → ℤ} {a : ℤ} {p q : Pt}
    (h : slope X Y a q % 3 = slope X Y a p % 3) :
    a*(Y q-Y p) ≡ X q-X p [ZMOD 3] := by
  rw [Int.modEq_iff_dvd]
  have ht : slope X Y a p ≡ slope X Y a q [ZMOD 3] := h.symm
  convert Int.modEq_iff_dvd.mp ht using 1
  unfold slope
  ring

variable {S : Board} {X Y : Pt → ℤ}

lemma Pencils.six (h : Pencils S X Y) : S.card ≤ 6 := sum_three (h 0)

lemma planar_four (h : Pencils S X Y) (hy : ∀ i, (slice S Y 3 i).card ≤ 2) :
    S.card ≤ 4 := by
  by_contra! he
  have point : ∀ i, 0 < (slice S Y 3 i).card → S.card ≤ (slice S Y 3 i).card + 3 := by
    intro i hi
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hi
    have hp' := mem_slice.mp hp
    have e := point_bound hp'.1 Y (slope X Y 0) (slope X Y 1) (slope X Y (-1))
      (fun q _ => pencil X Y p q) (h 0 _) (h 1 _) (h (-1) _)
    rw [hp'.2] at e
    exact e
  have e := slices_three S Y
  have p0 := point 0
  have p1 := point 1
  have p2 := point 2
  have z0 := hy 0
  have z1 := hy 1
  have z2 := hy 2
  omega

/-- A pair repeated modulo 3 in a set of size at least 5 would
trap the whole set in a row, contradicting the row bound. -/
lemma Pencils.separate (h : Pencils S X Y)
    (hr : ∀ i, (slice S Y 3 i).card ≤ 4) (hc : 5 ≤ S.card)
    {p q : Pt} (hp : p ∈ S) (hq : q ∈ S)
    (hx : X p % 3 = X q % 3) (hy : Y p % 3 = Y q % 3) : p = q := by
  by_contra hne
  have trapped : S ⊆ slice S Y 3 (Y p % 3) := by
    intro r h'
    refine mem_slice.mpr ⟨h',?_⟩
    by_contra he
    have pr : p ≠ r := by intro e; subst r; exact he rfl
    have qr : q ≠ r := by intro e; subst r; exact he hy.symm
    have clash : ∀ a, slope X Y a r % 3 = slope X Y a p % 3 → False := by
      intro a ha
      have hab : slope X Y a q % 3 = slope X Y a p % 3 :=
        Int.ModEq.sub (show X q ≡ X p [ZMOD 3] from hx.symm)
          ((show Y q ≡ Y p [ZMOD 3] from hy.symm).mul_left a)
      exact (not_lt.mpr (h a _)) (Finset.two_lt_card_iff.mpr
        ⟨p,q,r,mem_slice.mpr ⟨hp,rfl⟩,mem_slice.mpr ⟨hq,hab⟩,mem_slice.mpr ⟨h',ha⟩,hne,pr,qr⟩)
    rcases pencil X Y p r with he'|e|e|e
    · exact he he'
    · exact clash 0 e
    · exact clash 1 e
    · exact clash (-1) e
  have := (Finset.card_le_card trapped).trans (hr _)
  omega

end TorusSix
