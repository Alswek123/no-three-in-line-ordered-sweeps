import Matching
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-! Doubling by a half-turn. The colour chooses which coordinate is odd. -/
namespace Rectangle
open Function Finset
abbrev Pt := ℤ × ℤ
def plus (p : Pt) : ℤ := p.1+p.2
def minus (p : Pt) : ℤ := p.1-p.2

def bounded (s : Finset Pt) (L : Pt → ℤ) : Prop :=
  ∀ k : ℤ, (s.filter (fun p => L p = k)).card ≤ 2

def lines (s : Finset Pt) : Prop :=
  bounded s Prod.fst ∧ bounded s Prod.snd ∧ bounded s plus ∧ bounded s minus

def box (q : ℕ) (e : ℤ) (s : Finset Pt) : Prop :=
  ∀ p ∈ s, 0 ≤ p.1 ∧ p.1 < q ∧ 0 ≤ p.2 ∧ p.2 ≤ q ∧ (p.1+p.2)%2=e

variable {s : Finset Pt} {q : ℕ} {e : ℤ}
abbrev Inp (s : Finset Pt) := ↥s
abbrev Idx (s : Finset Pt) := Inp s × Bool

lemma degree_of_cap {L : Pt → ℤ} (h : bounded s L) :
    degreeTwo (fun a : Inp s => L a.val) := by
  intro a b c hab hac ab ac
  by_contra bc
  apply (not_lt.mpr (h (L a.val)))
  refine two_lt_card.mpr ⟨a.val,mem_filter.mpr ⟨a.property,rfl⟩,
    b.val,mem_filter.mpr ⟨b.property,hab.symm⟩,c.val,mem_filter.mpr ⟨c.property,hac.symm⟩,
    fun e => ab (Subtype.ext e),fun e => ac (Subtype.ext e),fun e => bc (Subtype.ext e)⟩

lemma by_bit {L : Idx s → ℤ}
    (h : ∀ a b, L a = L b → a.2 = b.2 → a=b) : degreeTwo L := by
  intro a b c hab hac ab ac
  apply h b c (hab.symm.trans hac)
  have e : a.2 ≠ b.2 := fun u => ab (h a b hab u)
  have l : a.2 ≠ c.2 := fun u => ac (h a c hac u)
  revert e l
  cases a.2 <;> cases b.2 <;> cases c.2 <;> decide

lemma by_parent {L : Idx s → ℤ} {K : Inp s → ℤ} (h : degreeTwo K)
    (k : ∀ a b, L a = L b → K a.1 = K b.1 ∧ (a.1=b.1 → a=b)) :
    degreeTwo L := by
  intro a b c u v ab ac
  have i := k a b u
  have j := k a c v
  have x := h _ _ _ i.1 j.1 (fun e => ab (i.2 e)) (fun e => ac (j.2 e))
  exact (k b c (u.symm.trans v)).2 x

def valid (C : Inp s → Bool) : Prop :=
  ∀ a b, C a = C b → a.val.1=b.val.1 ∨ a.val.2=b.val.2 → a=b

def loc (C : Inp s → Bool) (a : Inp s) : Pt :=
  if C a then (2*a.val.1+1,2*a.val.2) else (2*a.val.2,2*a.val.1+1)

def duo (q : ℕ) (C : Inp s → Bool) (w : Idx s) : Pt :=
  let p := loc C w.1
  if w.2 then ((2*q:ℤ)-p.1,(2*q:ℤ)-p.2) else p

variable {C : Inp s → Bool}

lemma splitLoc (h : valid C) (a b : Inp s)
    (e : (loc C a).1=(loc C b).1 ∨ (loc C a).2=(loc C b).2) : a=b := by
  cases ea : C a <;> cases eb : C b <;> simp only [loc,ea,eb,Bool.false_eq_true,
    ↓reduceIte] at e
  · exact h a b (ea.trans eb.symm) (by omega)
  · omega
  · omega
  · exact h a b (ea.trans eb.symm) (by omega)

lemma splitDuo (q : ℕ) (h : valid C) (a b : Idx s)
    (e : (duo q C a).1=(duo q C b).1 ∨ (duo q C a).2=(duo q C b).2)
    (t : a.2 = b.2) : a=b := by
  refine Prod.ext (splitLoc h _ _ ?_) t
  unfold duo at e
  dsimp only at e
  rw [t] at e
  split at e <;> first | exact e | (dsimp only at e; omega)

lemma addform (q : ℕ) (C : Inp s → Bool) (a : Idx s) :
    plus (duo q C a) = if a.2 then 4*(q:ℤ)-(2*plus a.1.val+1)
      else 2*plus a.1.val+1 := by
  cases e : a.2 <;> cases k : C a.1 <;> simp [duo,loc,e,k,plus] <;> omega

lemma subform (q : ℕ) (C : Inp s → Bool) (a : Idx s) :
    minus (duo q C a) = if a.2 = C a.1 then -(2*minus a.1.val+1)
      else 2*minus a.1.val+1 := by
  cases e : a.2 <;> cases k : C a.1 <;> simp [duo,loc,e,k,minus] <;> omega

lemma addkey (b : box q e s) (C : Inp s → Bool) (i j : Idx s)
    (h : plus (duo q C i) = plus (duo q C j)) :
    plus i.1.val = plus j.1.val ∧ i.2=j.2 := by
  rw [addform,addform] at h
  have hi := (b _ i.1.property).2.2.2.2
  have hj := (b _ j.1.property).2.2.2.2
  unfold plus at *
  cases ei : i.2 <;> cases ej : j.2 <;> simp only [ei,ej,Bool.false_eq_true,
    ↓reduceIte] at h <;> first | omega | exact ⟨by omega,rfl⟩

lemma subkey (b : box q e s) (C : Inp s → Bool) (i j : Idx s)
    (h : minus (duo q C i) = minus (duo q C j)) :
    minus i.1.val = minus j.1.val ∧ (i.1=j.1 → i=j) := by
  rw [subform,subform] at h
  have hi := (b _ i.1.property).2.2.2.2
  have hj := (b _ j.1.property).2.2.2.2
  unfold minus at *
  split at h <;> split at h
  · rename_i ei ej
    exact ⟨by omega,fun u => Prod.ext u (ei.trans ((congrArg C u).trans ej.symm))⟩
  · omega
  · omega
  · rename_i ei ej
    refine ⟨by omega, fun u => Prod.ext u ?_⟩
    rw [u] at ei
    revert ei ej
    cases i.2 <;> cases j.2 <;> cases C j.1 <;> decide

lemma one_to_one (b : box q e s) (h : valid C) : Injective (duo q C) := by
  intro i j w
  exact splitDuo q h i j (Or.inl (congrArg Prod.fst w))
    (addkey b C i j (congrArg plus w)).2

lemma degrees (b : box q e s) (h : valid C) (k : lines s) :
    degreeTwo (fun i => (duo q C i).1) ∧ degreeTwo (fun i => (duo q C i).2) ∧
    degreeTwo (fun i => plus (duo q C i)) ∧ degreeTwo (fun i => minus (duo q C i)) := by
  refine ⟨by_bit (fun i j e => splitDuo q h i j (.inl e)),
    by_bit (fun i j e => splitDuo q h i j (.inr e)),
    by_parent (degree_of_cap k.2.2.1) ?_, by_parent (degree_of_cap k.2.2.2) (subkey b C)⟩
  intro i j w
  have m := addkey b C i j w
  exact ⟨m.1,fun u => Prod.ext u m.2⟩

end Rectangle
