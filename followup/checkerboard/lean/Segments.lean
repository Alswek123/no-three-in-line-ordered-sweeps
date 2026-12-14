import Parameters
open MeasureTheory intervalIntegral
namespace Board
noncomputable section

/-- The variables here are x and 1-y in the paper. -/
def Covers (P Q : ℝ → ℝ) :=
  ∀ x z : ℝ, x ≤ z → z ≤ 1 → 1 ≤ x + z →
    1 ≤ P x + P z + Q (x+z-1) + Q (1+x-z)

def prim (P : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, P x
def between (a b t : ℝ) := (b-a)*t+a
def fee (P : ℝ → ℝ) (a b : ℝ) := ∫ t in (0:ℝ)..1, P (between a b t)

theorem primitive {P : ℝ → ℝ} (hp : Continuous P) (x y : ℝ) :
    span x y P = prim P y - prim P x := by
  have h := integral_add_adjacent_intervals (a:=0) (b:=x) (c:=y)
    (μ:=volume) (hp.intervalIntegrable _ _) (hp.intervalIntegrable _ _)
  unfold span prim
  linarith

theorem fee_identity {P : ℝ → ℝ} (hp : Continuous P) (a b h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (hd : b-a=k*h) :
    h * fee P a b = (prim P b - prim P a) / k := by
  have hn : b-a ≠ 0 := hd.symm ▸ mul_ne_zero hk hh.ne'
  unfold fee between
  rw [integral_comp_mul_add P hn,smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel,
      ← primitive hp]
  unfold span
  rw [hd]
  field_simp
  ring

theorem convex_le {a b c d t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h : a ≤ c) (k : b ≤ d) :
    between a b t ≤ between c d t := by
  unfold between
  linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_right k ht.1]

theorem segment {P Q : ℝ → ℝ} (hp : Continuous P) (hq : Continuous Q) (hc : Covers P Q)
    (a b c d h j k l n u v s z : ℝ)
    (hh : 0 < h) (hn : j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧ n ≠ 0)
    (dom : a ≤ c ∧ b ≤ d ∧ c ≤ 1 ∧ d ≤ 1 ∧ 1 ≤ a+c ∧ 1 ≤ b+d)
    (pts : a+c-1=u ∧ b+d-1=v ∧ 1+a-c=s ∧ 1+b-d=z)
    (dif : b-a=j*h ∧ d-c=k*h ∧ v-u=l*h ∧ z-s=n*h) :
    h ≤ (prim P b - prim P a)/j + (prim P d - prim P c)/k +
      (prim Q v - prim Q u)/l + (prim Q z - prim Q s)/n := by
  obtain ⟨hj,hk,hl,hn⟩ := hn
  obtain ⟨dj,dk,dl,dn⟩ := dif
  rw [← fee_identity hp _ _ _ _ hh hj dj,← fee_identity hp _ _ _ _ hh hk dk,
      ← fee_identity hq _ _ _ _ hh hl dl,← fee_identity hq _ _ _ _ hh hn dn,
      ← mul_add,← mul_add,← mul_add]
  apply le_mul_of_one_le_right hh.le
  have ct (R : ℝ → ℝ) (hr : Continuous R) (x y : ℝ) :
      Continuous (fun t => R (between x y t)) := by unfold between; fun_prop
  unfold fee
  rw [← integral_add ((ct P hp a b).intervalIntegrable _ _) ((ct P hp c d).intervalIntegrable _ _),
      ← integral_add (((ct P hp a b).add (ct P hp c d)).intervalIntegrable _ _)
        ((ct Q hq u v).intervalIntegrable _ _),
      ← integral_add ((((ct P hp a b).add (ct P hp c d)).add (ct Q hq u v)).intervalIntegrable _ _)
        ((ct Q hq s z).intervalIntegrable _ _)]
  convert integral_mono_on (μ:=volume) (f:=fun _ => (1:ℝ)) (a:=0) (b:=1) zero_le_one
    (continuous_const.intervalIntegrable _ _)
    (((((ct P hp a b).add (ct P hp c d)).add (ct Q hq u v)).add
       (ct Q hq s z)).intervalIntegrable _ _) _ using 1
  · simp
  intro t ht
  obtain ⟨ac,bd,c1,d1,lo,hi⟩ := dom
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pts
  have he := convex_le ht ac bd
  have he' := convex_le ht c1 d1
  have hj := convex_le ht lo hi
  have ha := hc _ _ he (by simpa [between] using he')
    (by unfold between at *; linarith)
  dsimp only
  convert ha using 2 <;> unfold between <;> ring

end
end Board
