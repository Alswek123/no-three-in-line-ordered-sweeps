import PrimitiveBoxes
import GridProblem
import Atlas

open Finset
noncomputable section
namespace Reveal



namespace Grid
abbrev Slope := Σ _k : ℕ, ℕ × ℕ
abbrev Index := Σ _v : Slope, ℕ

def slopes (K : ℕ) : Finset Slope := (range K).sigma fun k => block k
def pencils (K n : ℕ) : Finset Index :=
  (slopes K).sigma fun v => range (2 * radius v.1 * n)

variable {n K k j : ℕ} {v w : ℕ × ℕ} {x y r : Site n}

def dot (v : ℕ × ℕ) (x : Site n) : ℕ :=
  v.1 * x.1.val + v.2 * x.2.val

def fiber (n : ℕ) (i : Index) : Finset (Site n) :=
  univ.filter fun x => dot i.1.2 x = i.2

@[simp] theorem fiber_mem {i : Index} : x ∈ fiber n i ↔ dot i.1.2 x = i.2 := by
  simp [fiber]

theorem coord (h : v ∈ block k) :
    (0 < v.1 ∧ v.1 ≤ radius k) ∧ (0 < v.2 ∧ v.2 ≤ radius k) :=
  boxmem.mp (mem_filter.mp h).1

theorem dot_range (h : v ∈ block k) (x : Site n) :
    dot v x < 2 * radius k * n := by
  obtain ⟨⟨ha,ar⟩,hb,br⟩ := coord h
  have hp : 0 < radius k := ha.trans_le ar
  have hs := (Nat.mul_le_mul_right x.1.val ar).trans_lt
    (Nat.mul_lt_mul_of_pos_left x.1.isLt hp)
  have ht := (Nat.mul_le_mul_right x.2.val br).trans_lt
    (Nat.mul_lt_mul_of_pos_left x.2.isLt hp)
  unfold dot
  rw [mul_assoc,two_mul]
  exact Nat.add_lt_add hs ht

theorem separate (h : v ∈ block k) (h' : v ∈ block j) : k = j := by
  suffices ∀ {l q : ℕ}, v ∈ block l → v ∈ block q → l ≤ q from
    Nat.le_antisymm (this h h') (this h' h)
  intro l q hl hq
  by_contra! hn
  have hm : radius q ≤ 4^l := Nat.pow_le_pow_right (by decide) hn
  obtain ⟨⟨ha,ar⟩,hb,br⟩ := coord hq
  exact (mem_filter.mp hl).2.1 (boxmem.mpr ⟨⟨ha,ar.trans hm⟩,hb,br.trans hm⟩)

theorem primitive_eq (h : v ∈ block k) (h' : w ∈ block j)
    (hc : v.1 * w.2 = w.1 * v.2) : v = w := by
  have hv := (mem_filter.mp h).2.2
  have hw := (mem_filter.mp h').2.2
  have e1 : v.1 = w.1 := Nat.dvd_antisymm
    (hv.dvd_of_dvd_mul_right (hc ▸ dvd_mul_right v.1 w.2 : v.1 ∣ w.1 * v.2))
    (hw.dvd_of_dvd_mul_right (hc.symm ▸ dvd_mul_right w.1 v.2 : w.1 ∣ v.1 * w.2))
  rw [← e1] at hc
  exact Prod.ext e1 (Nat.eq_of_mul_eq_mul_left (coord h).1.1 hc).symm

theorem parallel (ne : x ≠ y) (a : dot v x = dot v y) (b : dot w x = dot w y) :
    v.1*w.2 = w.1*v.2 := by
  have ha : (v.1:ℤ)*x.1.val + (v.2:ℤ)*x.2.val = (v.1:ℤ)*y.1.val + (v.2:ℤ)*y.2.val := by
    unfold dot at a
    exact_mod_cast a
  have hb : (w.1:ℤ)*x.1.val + (w.2:ℤ)*x.2.val = (w.1:ℤ)*y.1.val + (w.2:ℤ)*y.2.val := by
    unfold dot at b
    exact_mod_cast b
  let d := (v.1:ℤ)*w.2 - (w.1:ℤ)*v.2
  have hd : d = 0 := by
    by_contra hn
    have h1 : d * ((x.1.val:ℤ)-y.1.val) = 0 := by
      unfold d
      linear_combination (w.2:ℤ) * ha - (v.2:ℤ) * hb
    have h2 : d * ((x.2.val:ℤ)-y.2.val) = 0 := by
      unfold d
      linear_combination (v.1:ℤ) * hb - (w.1:ℤ) * ha
    have h3 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hn)
    have h4 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hn)
    exact ne (Prod.ext (Fin.ext (by exact_mod_cast h3)) (Fin.ext (by exact_mod_cast h4)))
  unfold d at hd
  exact_mod_cast sub_eq_zero.mp hd

def grid (K n : ℕ) : Atlas (Site n) Index where
  J := pencils K n
  line := fiber n
  shared := by
    rintro ⟨⟨k,v⟩,a⟩ ⟨⟨j,w⟩,b⟩ hi hj x y ne h1 h2 h3 h4
    simp only [pencils,slopes,mem_sigma] at hi hj
    simp only [fiber_mem] at h1 h2 h3 h4
    have e := primitive_eq hi.1.2 hj.1.2
      (parallel ne (h1.trans h2.symm) (h3.trans h4.symm))
    subst w
    have e' := separate hi.1.2 hj.1.2
    subst j
    rw [← h1,← h3]

theorem same_line (h : v ∈ block k) (a : dot v x = dot v r) (b : dot v y = dot v r) :
    ((x.1.val:ℤ)-r.1.val)*((y.2.val:ℤ)-r.2.val) =
    ((x.2.val:ℤ)-r.2.val)*((y.1.val:ℤ)-r.1.val) := by
  have ha : (v.1:ℤ)*x.1.val + (v.2:ℤ)*x.2.val = (v.1:ℤ)*r.1.val + (v.2:ℤ)*r.2.val := by
    unfold dot at a
    exact_mod_cast a
  have hb : (v.1:ℤ)*y.1.val + (v.2:ℤ)*y.2.val = (v.1:ℤ)*r.1.val + (v.2:ℤ)*r.2.val := by
    unfold dot at b
    exact_mod_cast b
  apply mul_left_cancel₀ (show (v.1:ℤ) ≠ 0 by exact_mod_cast (coord h).1.1.ne')
  linear_combination ((y.2.val:ℤ)-r.2.val)*ha - ((x.2.val:ℤ)-r.2.val)*hb

theorem allowed (K : ℕ) (F : Family (Site n)) (f : ∀ T ∈ F.sets, legalSet T) :
    (grid K n).legal F := by
  intro T hT i hi r hr x hx y hy ri xi yi rx ry xy
  have h : i.1.2 ∈ block i.1.1 := (mem_sigma.mp (mem_sigma.mp
    (show i ∈ pencils K n from hi)).1).2
  exact f T hT r hr x hx y hy rx ry xy (same_line h
    ((fiber_mem.mp xi).trans (fiber_mem.mp ri).symm)
    ((fiber_mem.mp yi).trans (fiber_mem.mp ri).symm))

end Grid
end Reveal
