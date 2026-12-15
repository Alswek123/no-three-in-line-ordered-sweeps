import OddIncidence

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Number of members of S incident with l. -/
def multiplicity (S : Finset (PG F)) (l : PG F) := (S.filter (Inc l)).card

/-- Odd secants of S. By symmetry, for a set of line coefficients S
this is the set of points covered an odd number of times. -/
def oddSecants (S : Finset (PG F)) := univ.filter fun l => Odd (multiplicity S l)

theorem total_bound (S : Finset (PG F)) :
    ∑ l,multiplicity S l ≤ S.card * (Fintype.card F + 1) := by
  unfold multiplicity
  simp_rw [card_filter]
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ S,(Fintype.card F + 1)) ?_ (by simp)
  apply sum_le_sum
  intro p _
  rw [← card_filter]
  exact through_count p

theorem blocking (S : Finset (PG F)) (size : S.card = Fintype.card F + 2)
    (all : ∀ l, 0 < multiplicity S l) :
    2*Fintype.card F-2 ≤ (oddSecants S).card := by
  have e : 2 * Fintype.card (PG F) ≤ (∑ l,multiplicity S l) + (oddSecants S).card := by
    rw [oddSecants,card_filter,← sum_add_distrib]
    refine le_trans (b := ∑ _ : PG F,(2:ℕ)) (by simp [mul_comm]) ?_
    apply sum_le_sum
    intro l _
    have pos := all l
    by_cases h : multiplicity S l = 1
    · simp [h]
    omega
  rw [pg_card] at e
  have b := total_bound S
  rw [size] at b
  apply Nat.sub_le_iff_le_add.mpr
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card (α := F)
  nlinarith [Nat.mul_le_mul_left (Fintype.card F) hq, show 1 ≤ Fintype.card F by omega]

omit [Fintype F] in
theorem in_chart (S : Finset (PG F)) (n : PG F) (v : S → F × F)
    (he : ∀ i : S, (forward n).act i.val = .inl (v i)) (l : AffLine F) :
    multiplicity S ((pull n).act (affine l)) = (affThrough v l).card := by
  rw [multiplicity,card_filter,← sum_attach S,affThrough,card_filter]
  have e : S.attach = univ := by ext; simp
  rw [e]
  apply sum_congr rfl
  intro i _
  simp only [inc_change,he i,affine_inc]

/-- The lower bound for all q+2 element sets in PG(2,F), q odd. -/
theorem projective_lower (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (size : S.card = Fintype.card F + 2) :
    2*Fintype.card F-2 ≤ (oddSecants S).card := by
  by_cases all : ∀ l, 0 < multiplicity S l
  · exact blocking S size all
  push_neg at all
  obtain ⟨n,hn⟩ := all
  have hf (i : S) : ∃ v : F × F,(forward n).act i.val = .inl v := by
    apply finite_chart
    intro hi
    have pos : 0 < multiplicity S n := card_pos.mpr ⟨i.val,mem_filter.mpr ⟨i.property,hi⟩⟩
    omega
  choose v hv using hf
  have inj : Function.Injective v := by
    intro i j e
    apply Subtype.ext
    apply (forward n).act_inj
    rw [hv,hv,e]
  have b := affine_lower h v inj (by rw [Fintype.card_coe,size])
  refine b.trans (card_le_card_of_injOn ((pull n).act ∘ affine) ?_
    ((pull n).act_inj.comp affine_inj).injOn)
  intro l hl
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [Function.comp_apply,in_chart S n v hv]
  exact (mem_filter.mp hl).2

end OddSecants
