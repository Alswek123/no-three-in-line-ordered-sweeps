import Guards
import GeoBucket
import RiskVolume
import Tilt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Heil
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {n : ℕ} {i j k v w : Site n}

def index (i : Site n) := n*i.1.val + i.2.val

lemma before_index : Before i j ↔ index i < index j := by
  have h {u v : Site n} (hu : u.1.val < v.1.val) : index u < index v := by
    have a := Nat.mul_le_mul_left n hu
    rw [Nat.mul_succ] at a
    unfold index
    omega
  constructor
  · rintro (a|⟨a,b⟩)
    · exact h a
    · simp [index,a,b]
  · intro g
    rcases lt_trichotomy i.1.val j.1.val with x|x|x
    · exact Or.inl x
    · exact Or.inr ⟨x,by simpa [index,x] using g⟩
    · exact False.elim (not_lt.mpr (h x).le g)

lemma index_inj : Function.Injective (@index n) := by
  intro i j e
  have f : ¬Before i j := fun h => (before_index.mp h).ne e
  have g : ¬Before j i := fun h => (before_index.mp h).ne e.symm
  unfold Before at f g
  apply Prod.ext <;> apply Fin.ext <;> omega

structure Board (n : ℕ) where
  B : ℕ
  R : ℕ
  H : ℕ
  m : ℝ
  β : ℝ
  δ : ℝ
  pos : 0 < m
  start : m ≤ β
  fine : β ≤ δ/4
  tiny : δ = 1/10^10

namespace Board
variable (c : Board n)

def watch (x : Site n → Bool) (i v : Site n) :=
  share c.H i v ∨
    (c.H < height v i ∧ ∃ r ∈ Risk.wit c.B c.R v i, x r)

def lineset := (univ : Finset (Site n)).biUnion (fun v => buckets v c.H)

def limit (L : Finset (Site n)) := if ∃ v, L ∈ highPencil v c.H then c.δ else 2

def scan : Plan (Site n) where
  m := c.m
  β := c.β
  δ := c.δ
  pos := c.pos
  start := c.start
  small := by linarith [c.fine,c.tiny]
  fine := by linarith [c.fine,c.tiny]
  rank := index
  inj := index_inj
  near i v := i ≠ v ∧ dist i v ≤ c.B*c.R
  off u v i := i ∉ line u v
  cap := c.limit
  good := by intro L; unfold limit; split <;> linarith [c.tiny]
  tracks := c.lineset
  warn := c.watch

abbrev Final := c.scan.End

def risks (v : Site n) :=
  (badPairs c.B v).filter fun p => area p.1 p.2 v = 0 ∨ c.H < height p.1 p.2

variable {c} {z : c.Final}
lemma all (z : c.Final) (i : Site n) : i ∈ z.val.used := by rw [z.property.2]; simp

lemma targeted (ha : z.val.aim i v) :
    Before i v ∧ (share c.H i v ∨
      (c.H < height v i ∧ ∃ r ∈ Risk.wit c.B c.R v i, Before r i ∧ z.val.hit r)) := by
  obtain ⟨s,hs,f,pr,_,e,_,_⟩ := z.property.1.origin _ (all z i)
  rw [e] at ha
  obtain ⟨hv,ne,_,t⟩ := ha
  refine ⟨before_index.mpr (lt_of_le_of_ne (f.2 _ hv)
    (fun eq => ne (c.scan.inj eq.symm))),?_⟩
  rcases t with a|⟨b,r,hr,x⟩
  · exact Or.inl a
  · have seen : r ∈ s.used := by
      by_contra h
      simp [hs.no_unseen r h] at x
    exact Or.inr ⟨b,r,hr,before_index.mpr (hs.prior _ seen _ f.1),(pr.hit _ seen).trans x⟩

lemma risk_aim (hr : c.H ≤ c.R) (ha : z.val.aim i v) :
    share c.H i v ∨ ∃ r, (r,i) ∈ c.risks v ∧ z.val.hit r := by
  obtain ⟨iv,h⟩ := targeted ha
  rcases h with a|⟨_,r,w,ri,x⟩
  · exact Or.inl a
  obtain ⟨_,_,small,e⟩ := (mem_filter.mp w).2
  have ar : area r i v = -area i r v := by unfold area; ring
  refine Or.inr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ri,iv,?_⟩,?_⟩,x⟩
  · simpa [ar] using small
  · change area r i v = 0 ∨ c.H < height r i
    rcases e with e|e
    · exact Or.inl (by simp [ar,e])
    · rw [geo_height_comm r i]
      exact Or.inr (hr.trans_lt e.2.2)

end Board

end
end Heil
