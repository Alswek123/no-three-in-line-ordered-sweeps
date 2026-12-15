import StepRoof
import StepLayers

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}

/-- Odd weights of small even sets versus weights of sets near the conic. -/
theorem locate {d D : ℕ} (hd : 2 ≤ d) (ran : d+2 ≤ D)
    (hq : Wide D (Fintype.card F)) (h : Odd (Fintype.card F))
    (even : Even d) (S : Finset (PG F)) (he : Even S.card)
    (hi : S.card ≤ Fintype.card F+1+D)
    (lo : d*Fintype.card F < (oddSecants S).card)
    (up : (oddSecants S).card ≤ (d+1)*(Fintype.card F+1)) :
    ∃ T : Projectivity F, (conic F ∆ S.image T.act).card=d := by
  rcases (stability ran hq h S hi).mp up with small|⟨T,t⟩
  · have u : S.card ≤ d := by rw [Nat.even_iff] at even he;omega
    exact (Nat.not_le_of_lt lo ((even_le S he).trans (Nat.mul_le_mul_right _ u))).elim
  refine ⟨T,le_antisymm t ?_⟩
  by_contra! b
  have i := delta_size (conic F) (S.image T.act)
  rw [conic_size,card_image_of_injective _ T.act_inj] at i
  have e : (conic F ∆ S.image T.act).card + 2 ≤ d := by
    rw [Nat.even_iff] at even he
    rw [Nat.odd_iff] at h
    have cm : (conic F ∆ S.image T.act).card % 2=0 := by omega
    omega
  have g := close_le (S:=S) (d:=d-2) h ⟨T,by omega⟩
  have j := wide_le (show 2 ≤ D by omega) hq
  have q : (d-2+1)*(Fintype.card F+1) ≤ d*Fintype.card F := by
    have a : d-2+1+1=d := by omega
    nlinarith
  exact Nat.not_le_of_lt lo (g.trans q)

theorem borders {d D : ℕ} (hd : 2 ≤ d) (ran : d+2 ≤ D)
    (hq : Wide D (Fintype.card F)) (h : Odd (Fintype.card F))
    (even : Even d) (S : Finset (PG F)) (he : Even S.card)
    (hi : S.card ≤ Fintype.card F+1+D)
    (lo : d*Fintype.card F < (oddSecants S).card)
    (up : (oddSecants S).card ≤ (d+1)*(Fintype.card F+1)) :
    (d+1)*(Fintype.card F+1) ≤ (oddSecants S).card+d*(d+3) ∧
    (oddSecants S).card ≤ (d+1)*Fintype.card F+1 ∧
    (oddSecants S).card+d ≤ S.card+d*Fintype.card F ∧
    (d+2)*(Fintype.card F+1) ≤ (oddSecants S).card+S.card+d*(d+2) := by
  obtain ⟨T,t⟩ := locate hd ran hq h even S he hi lo up
  obtain ⟨x,y,z,a⟩ := at_level h even S T t
  exact ⟨by nlinarith only [x,a],z,y,x⟩

end Larger.Inverse

end OddSecants
