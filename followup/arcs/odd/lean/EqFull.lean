import EqConic
noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

variable {F : Type*} [Field F]

def liftMap (n : PG F) : Vec F →ₗ[F] Vec F where
  toFun := (forward n).f
  map_add' := by
    rintro ⟨x,y,z⟩ ⟨r,s,t⟩
    rcases n with ⟨a,b⟩|(_|m) <;> simp [forward,colMap,Prod.ext_iff]
    all_goals ring
  map_smul' := (forward n).scale

theorem scale_parab {x : Vec F} {k : F} (hk : k ≠ 0) :
    parabEq (k • x) ↔ parabEq x := by
  change (k*x.1)^2 = k*x.2.1*(k*x.2.2) ↔ _
  rw [mul_pow,show k*x.2.1*(k*x.2.2) = k^2*(x.2.1*x.2.2) by ring,
    mul_right_inj' (pow_ne_zero 2 hk)]
  rfl

variable [Fintype F]

/-- The conic is specified by an invertible linear change of homogeneous
coordinates to the full zero set of X^2 - YZ. -/
def IsConic (S : Finset (PG F)) :=
  ∃ T : Vec F ≃ₗ[F] Vec F, ∀ p, p ∈ S ↔ parabEq (T (rep p))

theorem full_conic (S : Finset (PG F)) (size : S.card = Fintype.card F + 1)
    (T : Vec F →ₗ[F] Vec F) (inj : Function.Injective T)
    (sub : ∀ p ∈ S, parabEq (T (rep p))) : IsConic S := by
  let g : Change F := ⟨T,inj,fun k x => T.map_smul k x⟩
  let C : Finset (PG F) := insert (.inr none) (univ.image parab)
  have ce : C.card = Fintype.card F+1 := by
    unfold C
    rw [card_insert_of_not_mem (by simp [parab]),card_image_of_injective _ parab_inj,card_univ]
  have into (p : PG F) (hp : parabEq (T (rep p))) : g.act p ∈ C := by
    obtain ⟨k,hk,e⟩ := g.act_scale p
    have ok : parabEq (rep (g.act p)) := by rw [e];exact (scale_parab hk).mpr hp
    cases h : g.act p with
    | inl v =>
      rw [h] at ok
      change v.1^2 = v.2*1 at ok
      rw [mul_one] at ok
      exact mem_insert_of_mem (mem_image.mpr ⟨v.1,mem_univ _,congrArg Sum.inl (Prod.ext rfl ok)⟩)
    | inr d =>
      cases d with
      | none => exact mem_insert_self ..
      | some m => rw [h] at ok; simp [parabEq,rep] at ok
  have e : S.image g.act = C := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun p hp => into p (sub p hp)
    rw [card_image_of_injective _ g.act_inj,ce,size]
  refine ⟨LinearEquiv.ofBijective T ⟨inj,Finite.surjective_of_injective inj⟩,fun p => ⟨sub p,?_⟩⟩
  intro h
  have hp := into p h
  rw [← e] at hp
  obtain ⟨q,hq,he⟩ := mem_image.mp hp
  exact g.act_inj he ▸ hq

theorem chart_conic (odd : Odd (Fintype.card F)) (S : Finset (PG F))
    (size : S.card = Fintype.card F + 1) (arc : ∀ l, multiplicity S l ≤ 2)
    (n : PG F) (empty : ∀ p ∈ S, ¬Inc n p) : IsConic S := by
  choose v hv using fun i : S => finite_chart (empty i.val i.property)
  have A : Oval.Arc v := by
    constructor
    · rw [Fintype.card_coe,size]
    · intro i j h
      apply Subtype.ext
      apply (forward n).act_inj
      rw [hv,hv,h]
    intro l
    rw [← in_chart S n v hv]
    exact arc _
  obtain ⟨T,inj,hT⟩ := A.conic odd
  apply full_conic S size (T.comp (liftMap n)) (inj.comp (forward n).inj)
  intro p hp
  let i : S := ⟨p,hp⟩
  have e : parabEq (T (rep ((forward n).act i.val))) := by
    rw [hv]
    exact hT i
  obtain ⟨k,hk,ek⟩ := (forward n).act_scale i.val
  rw [ek,map_smul] at e
  exact (scale_parab hk).mp e

theorem equality_conic (odd : Odd (Fintype.card F)) (hq : 11 ≤ Fintype.card F)
    (S : Finset (PG F)) (size : S.card = Fintype.card F + 2)
    (eq : (oddSecants S).card = 2*Fintype.card F-2) :
    ∃ p ∈ S, IsConic (S.erase p) := by
  obtain ⟨n,hn⟩ := empty_line (by omega) size eq
  obtain ⟨p,hp,c,a⟩ := equality_arc odd hq S size eq
  exact ⟨p,hp,chart_conic odd _ c a n (fun x hx => hn x (mem_erase.mp hx).2)⟩
end OddSecants
