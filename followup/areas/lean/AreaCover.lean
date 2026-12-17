import AreaOval

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

open Oval
variable [Fintype I] [Fintype K] [Field F] [Fintype F]
variable {w : I → K} {v : I → F × F} {A B C D : K} {i j k : I}

namespace Four
variable {f : Four w A} {b : Binary w v} {t s : F}

theorem Chart.covers (u : Chart f b B t) {x : F} (x0 : x ≠ 0) (xt : x ≠ t) :
    ∃ i ∈ f.part B, (f.frame b).view (v i) = standardPt t x := by
  let M := f.frame b
  let φ := fun i => M.X (v i)
  let S := f.part B
  let W := (univ : Finset F) \ {0,t}
  have e (i : I) (hi : i ∈ S) : φ i ≠ 0 ∧ φ i ≠ t ∧
      M.view (v i) = standardPt t (φ i) := by
    have hx := (M.nonzero _ (f.near b (in_part.mp hi).2)).1
    exact ⟨hx,curve_point u.n1 hx (u.eqn i hi)⟩
  have eq : S.image φ = W := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have he := e i hi
      simp [W,he.1,he.2.1]
    have inj : Set.InjOn φ S := by
      intro i hi j hj eq
      obtain ⟨a,k⟩ := in_part.mp hi
      obtain ⟨c,d⟩ := in_part.mp hj
      exact Classical.byContradiction (fun ij => f.x_ne b k d a c ij eq)
    unfold W
    have sz : ({0,t} : Finset F).card = 2 := by simp [Ne.symm u.pos]
    rw [card_image_of_injOn inj,card_sdiff (subset_univ _),card_univ,sz]
    unfold S
    rw [part_size,u.full]
    omega
  have hx : x ∈ S.image φ := by rw [eq];simp [W,x0,xt]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨i,hi,(e _ hi).2.2⟩

theorem Chart.distinct (u : Chart f b B t) (z : Chart f b C s) (bc : B ≠ C) : t ≠ s := by
  intro eq
  subst s
  obtain ⟨i,hi⟩ := other b B
  have away := f.outside (show w i ≠ A by rw [hi];exact u.ne.symm)
  have he : i ∈ f.part B := in_part.mpr ⟨Or.inr hi,away.1⟩
  have ca := u.eqn i he
  have iz := (f.legal_at b away).1
  have e := curve_point u.n1 iz ca
  obtain ⟨j,hj,vj⟩ := z.covers iz e.1
  have ij := b.inj ((f.frame b).view_inj _ _ (f.near b away.1)
    (f.near b (in_part.mp hj).2) (e.2.trans vj.symm))
  subst j
  rcases (in_part.mp hj).1 with h|h
  · exact u.ne (h.symm.trans hi)
  exact bc (hi.symm.trans h)

theorem Chart.small (u : Chart f b B t) (z : Chart f b C s) (bc : B ≠ C) :
    (fiber w A).card ≤ 4 := by
  by_contra! big
  obtain ⟨i,h,c⟩ := f.fifth big
  exact u.distinct z bc (param_unique (f.legal_at b c)
    (u.eqn i (in_part.mpr ⟨Or.inl h,c.1⟩)) (z.eqn i (in_part.mpr ⟨Or.inl h,c.1⟩)))

abbrev domain (t x : F) := x ≠ 0 ∧ x ≠ 1 ∧ x ≠ t

theorem Chart.extra (u : Chart f b B t) (h : (fiber w A).card ≤ 4)
    {x : F} (hx : domain t x) :
    ∃ i, w i = B ∧ (f.frame b).view (v i) = standardPt t x := by
  obtain ⟨i,hi,e⟩ := u.covers hx.1 hx.2.2
  have ha : i ≠ f.d := by
    rintro rfl
    have d : (f.frame b).view (v f.d) = (1,1) := (f.frame b).origin
    exact hx.2.1 (congrArg Prod.fst (e.symm.trans d))
  obtain ⟨r,y⟩ := in_part.mp hi
  rcases r with r|r
  · have sub : ({i,f.d,f.a,f.b,f.c} : Finset I) ⊆ fiber w A := by
      simp [insert_subset_iff,mem_fiber,r,f.ha,f.hb,f.hc,f.hd]
    have c := (card_le_card sub).trans h
    simp [ha,y.1,y.2.1,y.2.2,f.ad.symm,f.bd.symm,f.cd.symm,f.ab,f.ac,f.bc] at c
  exact ⟨i,r,e⟩

end Four

end LatticeAreas
