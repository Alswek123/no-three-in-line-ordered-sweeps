import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-! A preconditioned row test over the reals. The proof is finite dimensional.
It uses neither a numerical solver nor an infinite iteration. -/
open Finset
namespace PairTest
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Price (n : ℕ) := Vec n →ₗ[ℝ] ℝ

variable {n : ℕ}
def act (A : Fin n → Vec n) : Vec n →ₗ[ℝ] Vec n where
  toFun x i := ∑ j, A i j * x j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' k x := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def spread (C : Fin n → Vec n) : Vec n →ₗ[ℝ] Vec n where
  toFun x := ∑ i, x i • C i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' k x := by simp [Finset.smul_sum,smul_smul]

def evaluate (v : Fin n → Price n) (x : Vec n) : Price n := ∑ j, x j • v j
theorem eval_act (v : Fin n → Price n) (x u : Vec n) :
    evaluate v x u = ∑ j, v j u * x j := by
  simp [evaluate, LinearMap.sum_apply, mul_comm]

def delta (p : ℝ) (i j : Fin n) := if i=j then p else 0
def RowBound (A : Fin n → Vec n) (p : ℝ) (r e : Vec n) : Prop :=
  ∀ i, |e i| + ∑ j, |A i j - delta p i j| * r j < p * r i

theorem inside_box {A : Fin n → Vec n} {p : ℝ} {r e x : Vec n} (hp : 0 < p)
    (hr : ∀ j, 0 < r j) (h : RowBound A p r e)
    (hx : ∀ i, |act A x i| ≤ |e i|) : ∀ i, |x i| < r i := by
  intro k
  by_contra! hk
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |x j| / r j) ⟨k,mem_univ _⟩
  let u := |x i| / r i
  have hu : 1 ≤ u := le_trans ((one_le_div (hr k)).mpr hk) (hi k (mem_univ _))
  have hpos : 0 < u := by linarith
  have hmax (j : Fin n) : |x j| ≤ u*r j := (div_le_iff₀ (hr j)).mp (hi j (mem_univ _))
  have he : u*r i = |x i| := div_mul_cancel₀ _ (hr i).ne'
  let f := fun j => (delta p i j - A i j) * x j
  have hs : ∑ j, f j = p*x i - act A x i := by
    simp only [f,sub_mul,sum_sub_distrib,delta,ite_mul,zero_mul]
    simp [act]
  have hb : |p*x i - act A x i| ≤ u * (∑ j, |A i j - delta p i j| * r j) := by
    rw [← hs,Finset.mul_sum]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    refine sum_le_sum fun j _ => ?_
    unfold f
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)).trans_eq (by ring)
  have hm := abs_add_le (p*x i-act A x i) (act A x i)
  rw [sub_add_cancel,abs_mul,abs_of_pos hp,← he] at hm
  have ee := mul_le_mul_of_nonneg_right hu (abs_nonneg (e i))
  have hh := mul_lt_mul_of_pos_left (h i) hpos
  linarith only [hb,hm,hx i,ee,hh]

theorem full_rank {A : Fin n → Vec n} {p : ℝ} {r e : Vec n} (hp : 0 < p)
    (hr : ∀ j, 0 < r j) (h : RowBound A p r e) :
    Function.Surjective (act A) := by
  apply LinearMap.surjective_of_injective
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  ext i
  change x i = 0
  by_contra hn
  let k := r i / x i
  have hk : act A (k • x) = 0 := by rw [map_smul,hx,smul_zero]
  have hz := inside_box hp hr h (x:=k • x) (by simp [hk]) i
  rw [Pi.smul_apply,smul_eq_mul,show k*x i = r i from div_mul_cancel₀ _ hn,abs_of_pos (hr i)] at hz
  exact (lt_irrefl _ hz)

theorem spans (v : Fin n → Price n) (C : Fin n → Vec n)
    (h : Function.Surjective (act (fun i j => v j (C i)))) :
    Function.Surjective (spread C) := by
  apply LinearMap.surjective_of_injective
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  change ∑ i, z i • C i = 0 at hz
  ext k
  obtain ⟨x,hx⟩ := h (fun i => if i=k then 1 else 0)
  have ht : ∀ i, evaluate v x (C i) = if i=k then 1 else 0 := fun i =>
    (eval_act _ _ _).trans (congrFun hx i)
  have hv := congrArg (evaluate v x) hz
  rw [map_sum,map_zero] at hv
  simpa [map_smul,ht] using hv

theorem feasible (v : Fin n → Price n) (b : Price n) (C : Fin n → Vec n)
    (w r : Vec n) {p : ℝ} (hp : 0 < p)
    (hr : ∀ j, 0 < r j) (hw : ∀ j, r j < w j)
    (h : RowBound (fun i j => v j (C i)) p r
      (fun i => (∑ j, v j (C i) * w j) - p*b (C i))) :
    ∃ z : Vec n, (∀ i, 0 < z i) ∧ (∀ u, (∑ j, v j u * z j) = b u) := by
  let A := fun i j => v j (C i)
  have ha := full_rank hp hr h
  obtain ⟨x,hx⟩ := ha (fun i => p*b (C i))
  refine ⟨fun i => x i/p,?_,?_⟩
  · intro i
    have hi := inside_box hp hr h (x:=w-x) (by
      intro j
      rw [map_sub,hx]
      exact le_rfl) i
    rw [Pi.sub_apply] at hi
    exact div_pos (by linarith [(abs_lt.mp hi).2,hw i]) hp
  · have hr' (i : Fin n) : evaluate v (fun j => x j/p) (C i) = b (C i) := by
      rw [eval_act]
      simp_rw [← mul_div_assoc]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul,← div_eq_mul_inv]
      exact (div_eq_iff hp.ne').mpr ((congrFun hx i).trans (mul_comm _ _))
    intro u
    obtain ⟨d,hd⟩ := spans v C ha u
    rw [← eval_act,← hd]
    change evaluate v _ (∑ i, d i • C i) = b (∑ i, d i • C i)
    simp_rw [map_sum,map_smul,hr']

end
end PairTest
