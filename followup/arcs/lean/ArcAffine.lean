import ArcLong
import Mathlib.Data.Set.Function

/-! Affine coordinates, including a change of chart about a chosen secant. -/
open Finset
noncomputable section
namespace ArcLift

variable {K : Type} [Field K]

def det (a b c : K × K) : K :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def Arc (S : Finset (K × K)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0

variable {S : Finset (K × K)} {a b c : K × K}

variable [DecidableEq K]

lemma Arc.swap (h : Arc S) : Arc (S.image Prod.swap) := by
  intro a ha b hb c hc
  obtain ⟨i,si,rfl⟩ := mem_image.mp ha
  obtain ⟨j,sj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,sk,rfl⟩ := mem_image.mp hc
  intro ne1 ne2 ne3 hz
  apply h i si j sj k sk (fun e => ne1 (congrArg _ e)) (fun e => ne2 (congrArg _ e))
    (fun e => ne3 (congrArg _ e))
  simp only [det,Prod.fst_swap,Prod.snd_swap] at hz ⊢
  linear_combination -hz

omit [DecidableEq K] in
lemma same_column (arc : Arc S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ne : a ≠ b) (e : a.1 = b.1) (ac : a ≠ c) (bc : b ≠ c) : c.1 ≠ a.1 := by
  intro eq
  apply arc a ha b hb c hc ne ac bc
  simp [det,eq,e]

lemma graph_exists (h : Arc S) (hor : Set.InjOn (Prod.fst : K × K → K) S) (ver : Set.InjOn (Prod.snd : K × K → K) S) :
    ∃ y : K → K, (∀ v ∈ S, v.2 = y v.1) ∧
       Set.InjOn y (S.image Prod.fst) ∧ Simple y (S.image Prod.fst) := by
  let y := fun j => (Function.invFunOn (Prod.fst : K × K → K) (↑S : Set (K × K)) j).2
  have e (a) (ha : a ∈ S) : a.2 = y a.1 := by
    unfold y
    rw [hor.leftInvOn_invFunOn ha]
  refine ⟨y,e,?_,?_⟩
  · intro i hi j hj eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact congrArg Prod.fst (ver ha hb ((e a ha).trans (eq.trans (e b hb).symm)))
  · intro i hi j hj k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hk
    intro ne1 ne2 ne3 hz
    apply h a ha b hb c hc (fun h => ne1 (congrArg _ h)) (fun h => ne2 (congrArg _ h))
      (fun h => ne3 (congrArg _ h))
    unfold slope at hz
    rw [← e a ha,← e b hb,← e c hc,div_eq_div_iff (sub_ne_zero.mpr ne1)
      (sub_ne_zero.mpr ne2)] at hz
    unfold det
    linear_combination -hz

def bearing (a u : K × K) := (u.2-a.2)/(u.1-a.1)
def chart (a b u : K × K) := (bearing a u,bearing b u)

omit [DecidableEq K] in
lemma bearing_ne (arc : Arc S) (ha : a ∈ S)
    {u v : K × K} (hu : u ∈ S) (hv : v ∈ S)
    (hx : u.1 ≠ a.1) (hy : v.1 ≠ a.1) (ne : u ≠ v) : bearing a u ≠ bearing a v := by
  intro eq
  apply arc a ha u hu v hv (fun e => hx (congrArg Prod.fst e.symm))
    (fun e => hy (congrArg Prod.fst e.symm)) ne
  unfold bearing at eq
  rw [div_eq_div_iff (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)] at eq
  unfold det
  linear_combination -eq

omit [DecidableEq K] in
lemma chart_det (a b u v w : K × K) (ab : a.1 = b.1)
    (hu : u.1 ≠ a.1) (hv : v.1 ≠ a.1) (hw : w.1 ≠ a.1) :
    det (chart a b u) (chart a b v) (chart a b w) =
      (a.2-b.2)*det u v w / ((u.1-a.1)*(v.1-a.1)*(w.1-a.1)) := by
  have nu := sub_ne_zero.mpr hu
  have nv := sub_ne_zero.mpr hv
  have nw := sub_ne_zero.mpr hw
  simp only [det,chart,bearing,← ab]
  field_simp
  ring

def offLine (S : Finset (K × K)) (a : K × K) :=
  S.filter fun u => u.1 ≠ a.1

lemma chart_conditions (arc : Arc S) (ha : a ∈ S) (hb : b ∈ S)
    (e : a.1 = b.1) (ne : a ≠ b) :
    let T := (offLine S a).image (chart a b)
    Arc T ∧ Set.InjOn (Prod.fst : K × K → K) T ∧ Set.InjOn (Prod.snd : K × K → K) T := by
  have diff : b.2 ≠ a.2 := fun h => ne (Prod.ext e h.symm)
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨su,nu⟩ := mem_filter.mp hu
    obtain ⟨sv,nv⟩ := mem_filter.mp hv
    obtain ⟨sw,nw⟩ := mem_filter.mp hw
    intro h1 h2 h3
    rw [chart_det a b u v w e nu nv nw]
    refine div_ne_zero (mul_ne_zero (sub_ne_zero.mpr diff.symm) ?_)
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr nu) (sub_ne_zero.mpr nv)) (sub_ne_zero.mpr nw))
    exact arc u su v sv w sw (fun x => h1 (congrArg _ x)) (fun x => h2 (congrArg _ x))
      (fun x => h3 (congrArg _ x))
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨su,nu⟩ := mem_filter.mp hu
    obtain ⟨sv,nv⟩ := mem_filter.mp hv
    intro eq
    exact congrArg (chart a b) (by_contra fun ne => bearing_ne arc ha su sv nu nv ne eq)
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨su,nu⟩ := mem_filter.mp hu
    obtain ⟨sv,nv⟩ := mem_filter.mp hv
    rw [e] at nu nv
    intro eq
    exact congrArg (chart a b) (by_contra fun ne => bearing_ne arc hb su sv nu nv ne eq)

end ArcLift
