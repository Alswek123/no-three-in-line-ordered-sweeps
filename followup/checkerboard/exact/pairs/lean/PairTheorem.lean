import PairProject
import PairRange

/-! Statement and analytic proof of the sharp criterion up to Coverage.
The final file supplies the closed cover by kernel reduction. -/
open MeasureTheory
namespace PairTest
noncomputable section

def Feasible (a b c d : ℝ) :=
  ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
    Paired.Law μ Prod.fst Prod.snd a b c d

def Segments (a b c d : ℝ) :=
  ∃ xs : List Stick, xs.length ≤ 30 ∧ sound xs ∧ (xs.map Stick.w).sum = 1 ∧
    IsProbabilityMeasure (blend xs) ∧ Paired.Law (blend xs) Prod.fst Prod.snd a b c d

def Conditions (τ a b c d : ℝ) :=
  (b-a)+(d-c) = 2 ∧ (b^2-a^2)+(d^2-c^2) = 2 ∧
  (b^3-a^3)+(d^3-c^3) = 4 ∧ 2*τ ≤ min (b-a) (d-c)

def Classification : Prop :=
  ∃ τ : ℝ, 8097/100000 < τ ∧ τ < 8098/100000 ∧
    36*τ^3-48*τ^2+16*τ-1 = 0 ∧
    (∀ a b c d : ℝ, a < b → b < c → c < d →
      (Feasible a b c d ↔ Conditions τ a b c d) ∧
      (Feasible a b c d → Segments a b c d)) ∧
    (∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ 2*τ = min (b-a) (d-c) ∧ Segments a b c d)

variable {τ a b c d : ℝ}

theorem needed (r : Limit τ) (h : Feasible a b c d) : Conditions τ a b c d := by
  obtain ⟨μ,hm,h⟩ := h
  letI := hm
  obtain ⟨x,y,z⟩ := Paired.moments h
  exact ⟨x,y,z,le_min (Paired.left_width h r.2.1 r.2.2)
    (by linarith only [Paired.left_width h.reflect r.2.1 r.2.2])⟩

theorem produced (full : Coverage) (r : Limit τ) (ab : a < b) (bc : b < c) (cd : c < d)
    (h : Conditions τ a b c d) : Segments a b c d := by
  obtain ⟨x,y,z,w⟩ := h
  have o : Ordered ⟨a,b,c,d⟩ := ⟨ab,bc,cd⟩
  obtain ⟨p⟩ := sufficient full r o ⟨x,y,z⟩ w
  exact ⟨p.xs,p.count,p.good,p.mass,probability p,actual p o⟩

theorem attained (full : Coverage) (r : Limit τ) :
    ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ 2*τ = min (b-a) (d-c) ∧
      Segments a b c d := by
  let q := (3/2-2*τ)/(1-τ)
  have lo : 0 < τ := by linarith [r.1]
  have hi : τ < 1/2 := by linarith [r.2.1]
  have hq : 1 < q := (one_lt_div (by linarith)).mpr (by linarith)
  have t := r.2.2
  unfold Paired.R at t
  have d : 12*τ*(1-τ)*(q^2-1)=1 := by
    have hn : 1-τ ≠ 0 := by linarith
    have f : q*(1-τ) = 3/2-2*τ := div_mul_cancel₀ _ hn
    apply mul_left_cancel₀ hn
    linear_combination t + 12*τ*(q*(1-τ)+(3/2-2*τ))*f
  let z := bands τ q
  have o : Ordered z := by
    simp only [Ordered,z,bands]
    refine ⟨?_,?_,?_⟩ <;> linarith
  have m : Moments z := by
    constructor <;> simp only [z,bands]
    · ring
    · ring
    · linear_combination d/2
  have w : 2*τ = min (z.b-z.a) (z.d-z.c) := by
    simp only [z,bands]
    rw [min_eq_left (by linarith)]
    ring
  exact ⟨z.a,z.b,z.c,z.d,o.1,o.2.1,o.2.2,w,produced full r o.1 o.2.1 o.2.2
    ⟨m.mass,m.mean,m.second,w.le⟩⟩

theorem classification_of_cover (full : Coverage) : Classification := by
  obtain ⟨t,r,s,h,_⟩ := Paired.root
  have hr : Limit t := ⟨r,s,h⟩
  refine ⟨t,r,s,h,?_,attained full hr⟩
  intro a b c d ab bc cd
  have suff := produced full hr ab bc cd
  refine ⟨⟨needed hr,?_⟩,fun h => suff (needed hr h)⟩
  intro hc
  obtain ⟨xs,_,_,_,hi,hj⟩ := suff hc
  exact ⟨blend xs,hi,hj⟩

#print axioms PairTest.classification_of_cover
end
end PairTest
