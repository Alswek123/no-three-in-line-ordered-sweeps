import FareyTheorem

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Recover both labels directly from grid coordinates.
A shape match means the same ordered affine parameter on two lines.
Each component on the first line must be compared with each component on
the second, allowing the two lines to have different directions. -/

def Triple (S : Board) (p q r : Vec) : Prop :=
  p ∈ S ∧ q ∈ S ∧ r ∈ S ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ det (q-p) (r-p) = 0

def Matches (p q r x y z : Vec) : Prop :=
  ∀ f g : Vec → ℤ, (f = Prod.fst ∨ f = Prod.snd) → (g = Prod.fst ∨ g = Prod.snd) →
   f (q-p) * g (z-x) = f (r-p) * g (y-x)

def OnlyDirection (S : Board) (p q r : Vec) : Prop :=
  ∀ x y z, Triple S x y z → ({p,q,r} : Board) ≠ {x,y,z} → det (q-p) (y-x) ≠ 0

def OnlyRatio (S : Board) (p q r : Vec) : Prop :=
  ∀ x y z, Triple S x y z → ({p,q,r} : Board) ≠ {x,y,z} → ¬Matches p q r x y z

def UniqueLabel (S : Board) : Prop :=
  ∀ p q r, Triple S p q r → OnlyDirection S p q r ∨ OnlyRatio S p q r

theorem Triple.reduced {n : ℕ} {S : Board} (hg : S ⊆ grid n)
    {p q r : Vec} (t : Triple S p q r) :
    ∃ c : Code, Occurs n S p c ∧ q = p + first c ∧ r = p + last c ∧
      sites p c = {p,q,r} ∧ c.u.1 ≠ 0 := by
  obtain ⟨a,b,d,e,f,g,h⟩ := t
  obtain ⟨c,u,y,z,s,v⟩ := realize hg a b d e f g h
  refine ⟨c,⟨u,s,v⟩,y,z,by rw [sites,← y,← z],?_⟩
  intro he
  apply e
  rw [y]
  simp [first, he, times, Prod.ext_iff]

private theorem coord {v : Vec} (hp : primitive v) :
    ∃ f : Vec → ℤ, (f = Prod.fst ∨ f = Prod.snd) ∧ f v ≠ 0 := by
  rcases ne_or_eq v.1 0 with a | a
  · exact ⟨_,Or.inl rfl,a⟩
  refine ⟨_,Or.inr rfl,?_⟩
  intro b
  have h := positive_vec hp
  change v.2 = 0 at b
  simp [height,a,b] at h

private theorem coord_mul {f : Vec → ℤ} (hf : f = Prod.fst ∨ f = Prod.snd)
    (b : ℤ) (v : Vec) : f (times b v) = b * f v := by
  rcases hf with rfl | rfl <;> rfl

theorem match_code {n : ℕ} {p x : Vec} {c e : Code} (gc : Good n c) (ge : Good n e) :
    Matches p (p+first c) (p+last c) x (x+first e) (x+last e) ↔ det c.u e.u = 0 := by
  simp only [Matches,add_sub_cancel_left,first,last]
  constructor
  · intro hm
    obtain ⟨f,hf,nf⟩ := coord gc.1
    obtain ⟨g,hg,ng⟩ := coord ge.1
    have z := hm f g hf hg
    simp only [coord_mul hf,coord_mul hg] at z
    have b : (c.k : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt gc.2.2.2.2.1)
    have d : (e.k : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt ge.2.2.2.2.1)
    apply (mul_eq_zero.mp (show det c.u e.u * (c.k * (e.k:ℤ) * f c.v * g e.v) = 0 from ?_)).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero b d) nf) ng)
    unfold det
    linear_combination z
  · intro hm f g hf hg
    simp only [coord_mul hf,coord_mul hg]
    unfold det at hm
    linear_combination (c.k * (e.k:ℤ) * f c.v * g e.v) * hm

theorem dir_code {n : ℕ} {p x : Vec} {c e : Code} (gc : Good n c) (ge : Good n e)
    (hc : c.u.1 ≠ 0) (he : e.u.1 ≠ 0) (h : det c.v e.v ≠ 0) :
    det (p+first c-p) (x+first e-x) ≠ 0 := by
  have b : (c.k : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt gc.2.2.2.2.1)
  have d : (e.k : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt ge.2.2.2.2.1)
  rw [add_sub_cancel_left,add_sub_cancel_left,
    show det (first c) (first e) = (c.u.1*c.k)*(e.u.1*e.k)*det c.v e.v by
      simp only [det,first,times]
      ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc b) (mul_ne_zero he d)) h

end Separation
