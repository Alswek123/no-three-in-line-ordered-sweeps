import AreaConic
import AreaScale

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

def exception (m : ℕ) := m=2 ∨ m=4 ∨ m=6 ∨ m=10

/-- The last possible exception in the region N > m.
For a composite outside the exceptional list this is simply m.
No assertion of attainability at N=m is intended. -/
def boundary (m : ℕ) :=
  if exception m then m+2 else if m=1 ∨ m.Prime then m+1 else m

theorem upper (hm : 0 < m) : Limit m (boundary m) := by
  intro J _ P a
  have u := alternatives hm a
  unfold boundary
  by_cases e : exception m
  · rw [if_pos e]
    exact capacity hm P a
  rw [if_neg e]
  change ¬(m=2 ∨ tiny m) at e
  rcases u with u|⟨d,u⟩|⟨d,u⟩
  · split <;> omega
  · rwa [if_pos d]
  exact (e d).elim

theorem possible_two : possible 1 2 := by
  let x : Point := (0,0)
  let y : Point := (0,1)
  have n : x ≠ y := by decide
  refine ⟨{x,y},by simp [n],?_,?_⟩
  · intro a ha b hb c hc ab ac bc
    simp only [mem_insert,mem_singleton] at ha hb hc
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> contradiction
  rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc,_⟩
  simp only [mem_insert,mem_singleton] at ha hb hc
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> contradiction

theorem no_triple_avoid {S : Finset Point} (h : ¬tripleAt S m) :
    Avoid m (fun i : S => i.val) := by
  intro i j k ij ik jk e
  exact h ⟨_,i.property,_,j.property,_,k.property,Subtype.val_injective.ne ij,
    Subtype.val_injective.ne ik,Subtype.val_injective.ne jk,e⟩

theorem possible.smaller (h : possible m n) (l : 3 ≤ t) (r : t ≤ n) :
    possible m t := by
  obtain ⟨S,size,_,miss⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe,size];exact r)
  exact realize ((no_triple_avoid miss).restrict f f.injective) (Fintype.card_fin _) l

theorem sharp_cases (hm : 0 < m) (lt : m < n) (le : n ≤ boundary m) :
    possible m n := by
  unfold boundary at le
  split at le
  · rename_i h
    exact (exceptional h).smaller (by unfold exception at h;omega) le
  rename_i h
  split at le
  · rename_i k
    have e : n=m+1 := by omega
    rw [e]
    rcases k with rfl|hp
    · exact possible_two
    have := hp.two_le
    exact odd_sharp hp (by unfold exception at h;omega)
  omega

/-- Complete decision for the range with more points than the modulus. -/
theorem classification (hm : 0 < m) (lt : m < n) :
    (∀ S : Finset Point, S.card = n → general S → area S m) ↔ boundary m < n := by
  constructor
  · intro all
    by_contra! hu
    obtain ⟨S,hs,hg,bad⟩ := sharp_cases hm lt hu
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,_,h⟩ := all _ hs hg
    exact bad ⟨x,hx,y,hy,z,hz,xy,xz,yz,h⟩
  intro h S hs hg
  apply area_of hg
  by_contra no
  have c := upper hm _ (no_triple_avoid no)
  rw [Fintype.card_coe,hs] at c
  omega

theorem edge_iff (n : ℕ) (big : 13 ≤ n) :
    (∀ S : Finset Point, S.card = n → general S → area S (n-1)) ↔ ¬ (n-1).Prime := by
  rw [classification (by omega) (by omega)]
  have e : ¬exception (n-1) := by unfold exception;omega
  rw [boundary,if_neg e]
  split
  · rename_i h
    have hp : (n-1).Prime := h.resolve_left (by omega)
    simp [hp]
    omega
  rename_i h
  exact iff_of_true (by omega) (fun p => h (Or.inr p))

end LatticeAreas
