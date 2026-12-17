import FareyBins
import FareyShift

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Small products of determinants generate two families of forbidden
sets. There are six sites for disjoint triples and five for intersecting
triples on distinct lines. It is safe to keep a superset of possible events. -/

def six (n L T : ℕ) : Finset Board :=
  ((pool n L T).biUnion fun z => loose n z.1 z.2).filter fun b => b.card = 6

def five (n L T : ℕ) : Finset Board :=
  ((pool n L T).biUnion fun z => tight n z.1 z.2).filter fun b => b.card = 5

theorem six_size {n L T : ℕ} {b : Board} (h : b ∈ six n L T) : b.card = 6 :=
  (mem_filter.mp h).2

theorem five_size {n L T : ℕ} {b : Board} (h : b ∈ five n L T) : b.card = 5 :=
  (mem_filter.mp h).2

theorem six_bound (n L T : ℕ) :
    (six n L T).card ≤ 51200*T*L^5*n^6 := by
  unfold six
  refine (card_filter_le _ _).trans ?_
  refine (card_biUnion_le_card_mul _ _ (n^4) (fun _ _ => loose_bound _ _ _)).trans ?_
  refine (Nat.mul_le_mul_right _ (pool_bound n L T)).trans ?_
  exact le_of_eq (by ring)

theorem five_bound (n L T : ℕ) :
    (five n L T).card ≤ 460800*T*L^5*n^4 := by
  unfold five
  refine (card_filter_le _ _).trans ?_
  refine (card_biUnion_le_card_mul _ _ (9*n^2) (fun _ _ => tight_bound _ _ _)).trans ?_
  refine (Nat.mul_le_mul_right _ (pool_bound n L T)).trans ?_
  exact le_of_eq (by ring)

theorem six_cover {n L T : ℕ} (hn : n < 2^L) (hT : T < 2^L)
    {c e : Code} {p q : Vec} (gc : Good n c) (ge : Good n e)
    (hp : p ∈ grid n) (hq : q ∈ grid n) (h : gap c e ≤ T)
    (hc : (sites p c ∪ sites q e).card = 6) :
    sites p c ∪ sites q e ∈ six n L T := by
  exact mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨(c,e),pool_mem hn hT gc ge h,loose_mem hp hq⟩,hc⟩

theorem five_cover {n L T : ℕ} (hn : n < 2^L) (hT : T < 2^L)
    {c e : Code} {p q x : Vec} (gc : Good n c) (ge : Good n e)
    (hx : x ∈ grid n) (hxp : x ∈ sites p c) (hxq : x ∈ sites q e) (h : gap c e ≤ T)
    (hc : (sites p c ∪ sites q e).card = 5) :
    sites p c ∪ sites q e ∈ five n L T := by
  exact mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨(c,e),pool_mem hn hT gc ge h,tight_mem hx hxp hxq⟩,hc⟩

def Avoid (S : Board) (F : Finset Board) : Prop := ∀ b ∈ F, ¬b ⊆ S

def Separated (n T : ℕ) (S : Board) : Prop :=
  ∀ p q c e, Good n c → Good n e → sites p c ⊆ S → sites q e ⊆ S →
    (sites p c ∪ sites q e).card = 6 → T < gap c e

def Joint (n U : ℕ) (S : Board) : Prop :=
  ∀ p q c e, Good n c → Good n e → sites p c ⊆ S → sites q e ⊆ S →
    (sites p c).card = 3 → (sites q e).card = 3 →
    (sites p c ∪ sites q e).card = 5 → U < gap c e

theorem avoidance {n L T U : ℕ} (hn : n < 2^L) (hT : T < 2^L) (hU : U < 2^L)
    {S : Board} (hg : S ⊆ grid n)
    (ha : Avoid S (six n L T)) (hb : Avoid S (five n L U)) :
    Separated n T S ∧ Joint n U S := by
  constructor
  · intro p q c e gc ge a b m
    have hp : p ∈ S := a (by simp [sites])
    have hq : q ∈ S := b (by simp [sites])
    by_contra! h
    exact ha _ (six_cover hn hT gc ge (hg hp) (hg hq) h m) (union_subset a b)
  · intro p q c e gc ge a b r s m
    have j := card_union_add_card_inter (sites p c) (sites q e)
    have k : 0 < (sites p c ∩ sites q e).card := by omega
    obtain ⟨x,hx⟩ := card_pos.mp k
    obtain ⟨v,w⟩ := mem_inter.mp hx
    by_contra! h
    exact hb _ (five_cover hn hU gc ge (hg (a v)) v w h m) (union_subset a b)

end Separation
