import FareyCover

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! A board without four collinear sites has only the two types of
overlap in the counting lemma. -/

def FourFree (S : Board) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    (S.filter fun z => det (y-x) (z-x) = 0).card ≤ 3

theorem FourFree.subset {R S : Board} (h : FourFree S) (hi : R ⊆ S) :
    FourFree R := by
  intro x hx y hy hn
  exact (card_le_card (filter_subset_filter _ hi)).trans (h x (hi hx) y (hi hy) hn)

theorem param {x p : Vec} {c : Code} (hx : x ∈ sites p c) :
    ∃ a : ℤ, x = p + times a c.v := by
  simp only [sites,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨0,by simp [times]⟩
  · exact ⟨c.u.1*c.k,rfl⟩
  · exact ⟨c.u.2*c.k,rfl⟩

theorem same_line {x y z p : Vec} {c : Code}
    (hx : x ∈ sites p c) (hy : y ∈ sites p c) (hz : z ∈ sites p c) :
    det (y-x) (z-x) = 0 := by
  obtain ⟨a,rfl⟩ := param hx
  obtain ⟨b,rfl⟩ := param hy
  obtain ⟨d,rfl⟩ := param hz
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, times]
  ring

theorem two_kinds {S : Board} {p q : Vec} {c e : Code} (hf : FourFree S)
    (a : sites p c ⊆ S) (b : sites q e ⊆ S)
    (r : (sites p c).card = 3) (s : (sites q e).card = 3) (d : sites p c ≠ sites q e) :
    (sites p c ∪ sites q e).card = 6 ∨ (sites p c ∪ sites q e).card = 5 := by
  have h := card_union_add_card_inter (sites p c) (sites q e)
  by_contra hbad
  have e0 : 1 < (sites p c ∩ sites q e).card := by omega
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp e0
  obtain ⟨x1,x2⟩ := mem_inter.mp hx
  obtain ⟨y1,y2⟩ := mem_inter.mp hy
  have sub : sites p c ∪ sites q e ⊆ S.filter (fun z => det (y-x) (z-x) = 0) := by
    intro z hz
    rcases mem_union.mp hz with t | t
    · exact mem_filter.mpr ⟨a t,same_line x1 y1 t⟩
    · exact mem_filter.mpr ⟨b t,same_line x2 y2 t⟩
  have k := (card_le_card sub).trans (hf x (a x1) y (a y1) hne)
  have t : sites p c = sites p c ∪ sites q e :=
    eq_of_subset_of_card_le subset_union_left (k.trans_eq r.symm)
  have u : sites q e = sites p c ∪ sites q e :=
    eq_of_subset_of_card_le subset_union_right (k.trans_eq s.symm)
  exact d (t.trans u.symm)

def Far (n T U : ℕ) (R : Board) : Prop :=
  ∀ p q c e, Good n c → Good n e → sites p c ⊆ R → sites q e ⊆ R →
    (sites p c).card = 3 → (sites q e).card = 3 → sites p c ≠ sites q e →
    T < gap c e ∧ ((sites p c ∩ sites q e).Nonempty → U < gap c e)

theorem combined {n T U : ℕ} (h : T ≤ U)
    {R : Board} (hf : FourFree R) (hp : Separated n T R) (hq : Joint n U R) :
    Far n T U R := by
  intro p q c e gc ge a b r s d
  rcases two_kinds hf a b r s d with z | z
  · refine ⟨hp p q c e gc ge a b z,?_⟩
    intro w
    have k := card_pos.mpr w
    have j := card_union_add_card_inter (sites p c) (sites q e)
    omega
  · have k := hq p q c e gc ge a b r s z
    exact ⟨lt_of_le_of_lt h k,fun _ => k⟩

end Separation
