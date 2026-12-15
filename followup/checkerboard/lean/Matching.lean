import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate

/-! Two families of disjoint pairs admit a common two-colouring. -/
noncomputable section
namespace Rectangle
open Function Finset
variable {α : Type}

def meet (t : α → α) (x y : α) : Prop := ∃ i j : ℕ, t^[i] x = t^[j] y

lemma self_meet (t : α → α) (x : α) : meet t x x := ⟨0,0,rfl⟩

lemma meet.symm {t : α → α} {x y : α} (h : meet t x y) : meet t y x := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨b,a,e.symm⟩

lemma meet.trans {t : α → α} {x y z : α} (h : meet t x y) (g : meet t y z) :
    meet t x z := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,l⟩ := g
  refine ⟨c+a,b+d,?_⟩
  rw [iterate_add_apply,e,← iterate_add_apply, Nat.add_comm c b,
      iterate_add_apply,l,iterate_add_apply]

variable {f g : α → α}

lemma not_even (hf : Involutive f) (hg : Involutive g) (sf : ∀ x, f x ≠ x) (sg : ∀ x, g x ≠ x)
    (n : ℕ) (x : α) : (f ∘ g)^[n] x ≠ f x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases n with
    | zero => exact (sf x).symm
    | succ n =>
      intro eq
      rw [iterate_succ_apply',comp_apply] at eq
      have e := hf.injective eq
      cases n with
      | zero => exact sg x e
      | succ n =>
        rw [iterate_succ_apply] at e
        apply ih n (by omega) ((f ∘ g) x)
        rw [comp_apply (f:=f) (g:=g),hf]
        simpa only [hg _,comp_apply] using congrArg g e

lemma apart (hf : Involutive f) (hg : Involutive g)
    (sf : ∀ x, f x ≠ x) (sg : ∀ x, g x ≠ x) (x : α) :
    ¬meet (f ∘ g) x (f x) := by
  rintro ⟨i,j,e⟩
  have hi : Injective (f ∘ g) := hf.injective.comp hg.injective
  rcases le_total i j with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [iterate_add_apply] at e
    apply not_even hf hg sf sg k (f x)
    exact ((hi.iterate i) e).symm.trans (hf x).symm
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [iterate_add_apply] at e
    exact not_even hf hg sf sg k x (hi.iterate j e)

lemma two_flips (hf : Involutive f) (hg : Involutive g)
    (sf : ∀ x, f x ≠ x) (sg : ∀ x, g x ≠ x) :
    ∃ c : α → Bool, (∀ x, c x ≠ c (f x)) ∧ (∀ x, c x ≠ c (g x)) := by
  classical
  let t := f ∘ g
  let s (x : α) := {y | meet t x y ∨ meet t (f x) y}
  have ne (x : α) : (s x).Nonempty := ⟨x,.inl (self_meet t x)⟩
  let pick (S : Set α) (h : S.Nonempty) := Classical.choose h
  let a (x : α) := pick (s x) (ne x)
  have same (x y : α) (h : s x = s y) : a x = a y := by
    dsimp only [a]
    congr 1
  let c := fun x => decide (meet t x (a x))
  refine ⟨c,?_⟩
  have flip (x : α) : c x ≠ c (f x) := by
    have h : s x = s (f x) := by
      ext y
      simp only [s,Set.mem_setOf_eq,hf x,or_comm]
    have he := same _ _ h
    have u : meet t x (a x) ∨ meet t (f x) (a x) := Classical.choose_spec (ne x)
    have v : ¬(meet t x (a x) ∧ meet t (f x) (a x)) :=
      fun z => apart hf hg sf sg x (z.1.trans z.2.symm)
    simp only [c,←he]
    rcases u with u|u
    · simp [u,show ¬meet t (f x) (a x) from fun w => v ⟨u,w⟩]
    · simp [u,show ¬meet t x (a x) from fun w => v ⟨w,u⟩]
  refine ⟨flip,fun x => ?_⟩
  have m : meet t (g x) (f x) := ⟨1,0,by simp [t,hg x]⟩
  have n : meet t (f (g x)) x := ⟨0,1,rfl⟩
  have h : s (g x) = s (f x) := by
    ext y
    simp only [s,Set.mem_setOf_eq,hf x]
    exact or_congr ⟨fun e => m.symm.trans e,fun e => m.trans e⟩
      ⟨fun e => n.symm.trans e,fun e => n.trans e⟩
  have h' : c (g x) = c (f x) := by
    simp only [c,same _ _ h,decide_eq_decide]
    exact ⟨fun e => m.symm.trans e,fun e => m.trans e⟩
  rw [h']
  exact flip x

def degreeTwo {β : Type} (F : α → β) : Prop :=
  ∀ a b c, F a = F b → F a = F c → a ≠ b → a ≠ c → b = c

open scoped Classical in
def mate {β : Type} (F : α → β) (z : α × Bool) : α × Bool :=
  if h : ∃ b, F z.1 = F b ∧ z.1 ≠ b then (Classical.choose h,z.2)
  else (z.1,!z.2)

lemma mate_eq {β : Type} {F : α → β} (h : degreeTwo F)
    (a b : α) (t : Bool) (e : F a = F b) (ne : a ≠ b) :
    mate F (a,t) = (b,t) := by
  have ex : ∃ i, F a = F i ∧ a ≠ i := ⟨b,e,ne⟩
  simp only [mate,dif_pos ex,Prod.mk.injEq,and_true]
  exact h a _ _ (Classical.choose_spec ex).1 e (Classical.choose_spec ex).2 ne

lemma mate_inv {β : Type} {F : α → β} (h : degreeTwo F) : Involutive (mate F) := by
  rintro ⟨a,t⟩
  by_cases e : ∃ i, F a = F i ∧ a ≠ i
  · obtain ⟨b,e,d⟩ := e
    rw [mate_eq h a b t e d,mate_eq h b a t e.symm d.symm]
  · have u (b : Bool) : mate F (a,b) = (a,!b) := by
      unfold mate
      exact dif_neg e
    rw [u,u,Bool.not_not]

lemma mate_free {β : Type} {F : α → β} (h : degreeTwo F) (x : α × Bool) :
    mate F x ≠ x := by
  obtain ⟨a,t⟩ := x
  by_cases e : ∃ i, F a = F i ∧ a ≠ i
  · obtain ⟨b,e,d⟩ := e
    rw [mate_eq h a b t e d]
    exact fun u => d (congrArg Prod.fst u.symm)
  · cases t <;> simp [mate,e]

theorem split_pairs {β γ : Type} {F : α → β} {G : α → γ}
    (h : degreeTwo F) (k : degreeTwo G) :
    ∃ c : α → Bool, ∀ a b, c a = c b → F a = F b ∨ G a = G b → a = b := by
  obtain ⟨c,s,t⟩ := two_flips (mate_inv h) (mate_inv k) (mate_free h) (mate_free k)
  refine ⟨fun a => c (a,false),fun a b e u => ?_⟩
  by_contra d
  rcases u with u|u
  · exact s (a,false) (e.trans (congrArg c (mate_eq h a b false u d).symm))
  · exact t (a,false) (e.trans (congrArg c (mate_eq k a b false u d).symm))

#print axioms split_pairs
end Rectangle
