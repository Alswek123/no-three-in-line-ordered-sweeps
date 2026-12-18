import MomLine
import MomRegular
import Mathlib.Data.Finset.Prod

namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {Ω V : Type*} {X Y : V → Ω → ℝ} {m β : ℝ}

structure Trials (X Y : V → Ω → ℝ) (m β : ℝ) : Prop where
  x0 : ∀ i ω, 0 ≤ X i ω
  x1 : ∀ i ω, X i ω ≤ 1
  y0 : ∀ i ω, 0 ≤ Y i ω
  y1 : ∀ i ω, Y i ω ≤ β
  hm : 0 ≤ m
  hb : 0 ≤ β

/-- `true` observes a hit, `false` a trial probability. -/
def mixed (X Y : V → Ω → ℝ) (j : V × Bool) (ω : Ω) : ℝ :=
  if j.2 then X j.1 ω else Y j.1 ω

def Trials.atoms (T : Trials X Y m β) : Atoms Ω (V × Bool) V where
  site := Prod.fst
  obs := mixed X Y
  cap j := if j.2 then 1 else β
  mass _ := m
  pos j ω := by unfold mixed; split; exact T.x0 _ _; exact T.y0 _ _
  ub j ω := by unfold mixed; split; exact T.x1 _ _; exact T.y1 _ _
  cap_pos j := by split; exact zero_le_one; exact T.hb
  mass_pos _ := T.hm

lemma Trials.mass (T : Trials X Y m β) (s : Finset (V × Bool)) :
    T.atoms.massProd s = m ^ s.card := by
  simp only [Atoms.massProd, atoms, prod_const]

lemma Trials.obs (T : Trials X Y m β) (s : Finset (V × Bool)) (ω : Ω) :
    T.atoms.obsProd s ω = ∏ j ∈ s, mixed X Y j ω := rfl

variable [DecidableEq V]

def pair (p : V × V) : Finset (V × Bool) := {(p.1,true), (p.2,false)}

lemma pair_layout {U : Finset (V × V)} {v : V} (T : Trials X Y m β)
    (hp : ∀ p ∈ U, p.1 ≠ p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v) :
    Layout T.atoms U pair 2 (fun j => j.1 ≠ v) := by
  constructor
  · intro p _
    simp [pair]
  · intro p h
    obtain ⟨hne, _, _⟩ := hp p h
    intro i hi j hj
    simp only [pair, mem_coe, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [Trials.atoms, hne, Ne.symm hne]
  · intro p h j hj
    simp only [pair, mem_insert, mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact (hp _ h).2.1
    · exact (hp _ h).2.2

lemma pair_obs (T : Trials X Y m β) (p : V × V) (ω : Ω) :
    T.atoms.obsProd (pair p) ω = X p.1 ω * Y p.2 ω := by
  simp [Trials.obs, pair, mixed]

lemma pair_price (T : Trials X Y m β) (S : Finset V) (p : V × V) :
    T.atoms.price S (pair p) =
      (if p.1 ∈ S then 1 else m) * (if p.2 ∈ S then β else m) := by
  simp [Atoms.price, Trials.atoms, pair]

lemma pair_price_le (T : Trials X Y m β) (hβ : β ≤ 1) (S : Finset V) (p : V × V) :
    T.atoms.price S (pair p) ≤
      (if p.1 ∈ S then 1 else m) * (if p.2 ∈ S then 1 else m) := by
  rw [pair_price]
  apply mul_le_mul_of_nonneg_left
  · split <;> first | exact hβ | exact le_rfl
  · split <;> first | exact zero_le_one | exact T.hm

lemma pair_next (T : Trials X Y m β) (s : Finset (V × Bool)) (p : V × V) :
    (T.atoms.next s (pair p)).image Prod.fst ⊆ insert p.1 (insert p.2 (s.image Prod.fst)) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  rcases mem_union.mp hj with hs|hf
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem Prod.fst hs))
  · have h := (mem_filter.mp hf).1
    simp only [pair, mem_insert, mem_singleton] at h
    rcases h with rfl|rfl <;> simp

lemma separated_step {close : V → V → Prop} (sym : ∀ i j, close i j → close j i)
    {v : V} {S R : Finset V} {p : V × V}
    (hS : separated close v S) (hp : regular close v S p)
    (hR : R ⊆ insert p.1 (insert p.2 S)) : separated close v R := by
  obtain ⟨h12, h1v, h2v, h⟩ := hp
  have ha {i} (hi : i ∈ R) : i = p.1 ∨ i = p.2 ∨ i ∈ S := by simpa using hR hi
  constructor
  · intro i hi
    rcases ha hi with rfl|rfl|hu
    · exact h1v
    · exact h2v
    · exact hS.1 _ hu
  · intro i hi j hj hne
    rcases ha hi with rfl|rfl|hu <;> rcases ha hj with rfl|rfl|hw
    · exact (hne rfl).elim
    · exact h12
    · exact (h j hw).1
    · exact mt (sym _ _) h12
    · exact (hne rfl).elim
    · exact (h j hw).2
    · exact mt (sym _ _) (h i hu).1
    · exact mt (sym _ _) (h i hu).2
    · exact hS.2 i hu j hw hne

end
end Heil.Mom
