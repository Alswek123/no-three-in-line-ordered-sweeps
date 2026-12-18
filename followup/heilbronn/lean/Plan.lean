import Average
import Mathlib.Data.Finset.Max
namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {V : Type} [DecidableEq V]

variable [Fintype V]

structure Plan (V : Type) where
  m : ℝ
  β : ℝ
  δ : ℝ
  pos : 0 < m
  start : m ≤ β
  small : β ≤ 1/20
  fine : 2*β ≤ δ
  rank : V → ℕ
  inj : Function.Injective rank
  near : V → V → Prop
  off : V → V → V → Prop
  cap : Finset V → ℝ
  good : ∀ L, 0 ≤ cap L
  tracks : Finset (Finset V)
  warn : (V → Bool) → V → V → Prop

namespace Book
def total (s : Book V) (L : Finset V) :=
  ∑ i ∈ s.used, if i ∈ L then fee (s.pay i) else 0

def cross (s : Book V) (d : Plan V) (v w : V) :=
  ∑ i ∈ s.used, if d.off v w i ∧ s.aim i v ∧ s.aim i w then fee (s.pay i) else 0

variable {s : Book V} {i : V} {p : ℝ} {a : V → Prop} {b : Bool}

omit [Fintype V] in
lemma put_total (hi : i ∉ s.used) (L : Finset V) :
    (s.put i p a b).total L = s.total L + (if i ∈ L then fee p else 0) := by
  unfold total
  simp only [put, sum_insert hi, Function.update_self]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  have ne : j ≠ i := by rintro rfl; contradiction
  simp only [Function.update_of_ne ne]

omit [Fintype V] in
lemma put_cross (hi : i ∉ s.used) (d : Plan V) (v w : V) :
    (s.put i p a b).cross d v w = s.cross d v w +
      (if d.off v w i ∧ a v ∧ a w then fee p else 0) := by
  unfold cross
  simp only [put, sum_insert hi, Function.update_self]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  have ne : j ≠ i := by rintro rfl; contradiction
  simp only [Function.update_of_ne ne]

end Book
namespace Plan

def closed (d : Plan V) (s : Book V) (i : V) :=
  d.β < s.q d.m i ∨
  (∃ r ∈ s.used, s.hit r ∧ d.near r i) ∨
  (∃ L ∈ d.tracks, i ∈ L ∧ d.cap L < s.total L) ∨
  (∃ v w, v ≠ w ∧ d.δ < s.cross d v w)

def prob (d : Plan V) (s : Book V) (i : V) :=
  if d.closed s i then 0 else s.q d.m i

def targets (d : Plan V) (s : Book V) (i v : V) :=
  v ∉ s.used ∧ v ≠ i ∧ s.q d.m v ≤ d.β ∧ d.warn s.hit i v

def step (d : Plan V) (s : Book V) (i : V) (b : Bool) :=
  s.put i (d.prob s i) (d.targets s i) b

def first (d : Plan V) (s : Book V) (i : V) :=
  i ∉ s.used ∧ ∀ j ∉ s.used, d.rank i ≤ d.rank j

inductive Reach (d : Plan V) : Book V → Prop
  | start : Reach d zeroBook
  | more {s i b} : Reach d s → d.first s i → (b = true → 0 < d.prob s i) →
      Reach d (d.step s i b)

variable {d : Plan V} {s : Book V} {i : V}
omit [Fintype V] in
lemma prices (d : Plan V) (s : Book V) (i : V) :
    0 ≤ d.prob s i ∧ d.prob s i ≤ d.β ∧ d.prob s i ≤ s.q d.m i := by
  have q0 : 0 ≤ s.q d.m i := Book.weight_nonneg d.pos.le _ _ _
  unfold prob
  split
  · exact ⟨le_rfl,d.pos.le.trans d.start,q0⟩
  · rename_i h
    exact ⟨q0,le_of_not_gt (fun e => h (Or.inl e)),le_rfl⟩

omit [Fintype V] in
lemma legal (hi : d.first s i) : Legal d.m s i (d.prob s i) (d.targets s i) :=
  ⟨hi.1,fun _ h g => g.1 h,(d.prices s i).1,
    (d.prices s i).2.1.trans d.small,(d.prices s i).2.2⟩

theorem viable (d : Plan V) : Viable d.m d.Reach := by
  intro s hs h
  have hne : (univ \ s.used).Nonempty := by
    by_contra! z
    apply h
    exact eq_univ_of_forall fun v => by
      by_contra n
      have t := mem_sdiff.mpr ⟨mem_univ v,n⟩
      exact z ⟨v,t⟩
  obtain ⟨i,hi,low⟩ := exists_min_image _ d.rank hne
  have f : d.first s i := ⟨(mem_sdiff.mp hi).2,
    fun j hj => low j (mem_sdiff.mpr ⟨mem_univ j,hj⟩)⟩
  exact ⟨i,_,_,legal f,.more (b:=false) hs f (by simp),
    fun e => .more (b:=true) hs f (fun _ => e)⟩

abbrev End (d : Plan V) := Terminal d.Reach

theorem sample (d : Plan V) : ∃ E, Average d.Reach d.m zeroBook E :=
  average_exists d.viable _ .start

end Plan

end
end Heil
