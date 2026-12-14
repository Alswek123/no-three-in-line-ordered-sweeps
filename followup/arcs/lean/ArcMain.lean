import ArcProblem
import ArcWindow

noncomputable section
open Finset
namespace ArcLift

def RealArc (S : Board) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) ≠ ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1)

lemma cap_of_line {β : Type} [DecidableEq β] {S : Board} (h : RealArc S)
    (f : Point → β) (aligned : ∀ a b c, f b = f a → f c = f a →
      ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) = ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1)) :
    CapTwo S f := by
  intro t
  by_contra! bad
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp bad
  obtain ⟨sa,ea⟩ := mem_filter.mp ha
  obtain ⟨sb,eb⟩ := mem_filter.mp hb
  obtain ⟨sc,ec⟩ := mem_filter.mp hc
  exact h a sa b sb c sc ab ac bc (aligned a b c (eb.trans ea.symm) (ec.trans ea.symm))

lemma diagonal_cap {S : Board} (h : RealArc S) (s : ℤ) : CapTwo S (form s) := by
  refine cap_of_line h (form s) ?_
  intro a b c h1 h2
  unfold form at *
  linear_combination ((b.1:ℤ)-a.1)*h2 - ((c.1:ℤ)-a.1)*h1

/-- The long-window inequality from the two determinant conditions. -/
theorem eight_fifths : eightFifths := by
  intro p n inst hp hn S inside plane residueArc
  apply long_window hp hn
  · refine ⟨fun a ha => (inside a ha).1, fun a ha => (inside a ha).2,
      cap_of_line plane Prod.fst ?_, cap_of_line plane Prod.snd ?_,
      diagonal_cap plane 1, diagonal_cap plane (-1)⟩
    · intro a b c hb hc
      simp [hb,hc]
    · intro a b c hb hc
      simp [hb,hc]
  · intro a ha b hb c hc ab ac bc
    exact sub_ne_zero.mpr (residueArc a ha b hb c hc ab ac bc)

#print axioms ArcLift.eight_fifths
end ArcLift
