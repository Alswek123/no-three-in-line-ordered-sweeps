import WinAffine

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! A finite transfer theorem. Each component is free to have a different
linear test after the substitution. The base form must come from one common
readout of the integer moment vectors. -/

variable {E V : Type*} [DecidableEq V] {D d : ℕ} {A : E → Finset V} {s : E → ℝ}

theorem baseOK (h : DenseFree A D) (ha : ∀ i, (A i).card = 3)
    (hs : ∀ i, s i*s i = 1) (hd : 0 < D)
    {B : List (Oper V)} (hb : ∀ P ∈ B, Safe A s 3 P) (hc : d+B.length*3 ≤ D) :
    OK A s d (word B (mom A D s)) :=
  word_safe hb ((init (expanding ha h) hs hd).lower hc)

section Family

variable {Ω I : Type*} [Fintype I] {T : Finset Ω} {K R t : ℝ} {k : ℕ}
    {p : Ω → ℝ} {v : Ω → I → ℤ}

theorem transfer (hp : ∀ w, 0 ≤ p w) (hst : Stable v p K T)
    (A : Ω → E → Finset V) (s : Ω → E → ℝ) (W : Ω → Kernel V)
    (hw : ∀ w ∈ T, OK (A w) (s w) (d+k) (W w))
    (g : Ω → Kernel V →ₗ[ℝ] ℝ)
    (hg : ∀ w ∈ T, ∀ U, OK (A w) (s w) d U → 0 ≤ g w U)
    (b : I → ℝ) (he : ∀ w ∈ T, readout b (v w) = g w (W w))
    (F : Ω → List (Oper V)) (hl : ∀ w ∈ T, (F w).length = k)
    (bad : Ω → Prop) [DecidablePred bad]
    (ht : 0 ≤ t) (hr : 0 ≤ R)
    (hlow : ∀ w ∈ T, ¬bad w → ∀ P ∈ F w,
        Safe (A w) (s w) 1 (P - t • (LinearMap.id : Oper V)))
    (habs : ∀ w ∈ T, ∀ P ∈ F w,
        Safe (A w) (s w) 1 (R • (LinearMap.id : Oper V) + P) ∧
        Safe (A w) (s w) 1 (R • (LinearMap.id : Oper V) - P))
    (hprob : (t^k+R^k) * K * (∑ w ∈ T.filter bad, p w) ≤ t^k) :
    0 ≤ ∑ w ∈ T, p w * g w (word (F w) (W w)) := by
  have pos : ∀ w ∈ T, 0 ≤ g w (W w) :=
    fun w h => hg w h _ ((hw w h).lower (by omega))
  refine hst.protect hp b he pos bad (pow_nonneg hr k) (pow_nonneg ht k) ?_ ?_ hprob
  · intro w h hb
    have hu := lower_product (k:=1) (L:=F w) (W:=W w) (g w) (hg w h)
      (by simpa [hl w h] using hw w h) ht (hlow w h hb)
    simpa [hl w h] using hu
  · intro w h
    have hu := absolute_product (k:=1) (L:=F w) (W:=W w) (g w) (hg w h)
      (by simpa [hl w h] using hw w h) (habs w h)
    simpa [hl w h, neg_mul] using (abs_le.mp hu).1

end Family

end Bundles
end Reveal
