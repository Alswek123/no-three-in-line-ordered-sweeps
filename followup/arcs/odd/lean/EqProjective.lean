import EqLarge
noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- An extremizer of order at least five has an empty line. -/
theorem empty_line {S : Finset (PG F)} (hq : 5 ≤ Fintype.card F)
    (size : S.card = Fintype.card F + 2)
    (eq : (oddSecants S).card = 2*Fintype.card F-2) :
    ∃ n : PG F, ∀ p ∈ S, ¬Inc n p := by
  by_contra! all
  have e : 2 * Fintype.card (PG F) ≤ (∑ l,multiplicity S l) + (oddSecants S).card := by
    rw [oddSecants,card_filter,← sum_add_distrib]
    refine le_trans (b := ∑ _ : PG F,(2:ℕ)) (by simp [mul_comm]) ?_
    apply sum_le_sum
    intro l _
    obtain ⟨p,hp,inc⟩ := all l
    have pos : 0 < multiplicity S l := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,inc⟩⟩
    by_cases h : multiplicity S l = 1
    · simp [h]
    omega
  rw [pg_card,eq] at e
  have b := total_bound S
  rw [size] at b
  have e' : 2*Fintype.card F-2 + 2 = 2*Fintype.card F := by omega
  nlinarith [Nat.mul_le_mul_left (Fintype.card F) hq]

theorem chart_rich {S : Finset (PG F)} (n : PG F) (v : S → F × F)
    (he : ∀ i : S, (forward n).act i.val = .inl (v i))
    {l : PG F} (h : 3 ≤ multiplicity S l) :
    ∃ r : AffLine F, (pull n).act (affine r) = l := by
  obtain ⟨a,rfl⟩ := (Finite.surjective_of_injective (pull n).act_inj) l
  have ha := mem_univ a
  rw [← all_lines] at ha
  rcases mem_insert.mp ha with rfl|h'
  · obtain ⟨p,hp⟩ := card_pos.mp (show 0 < multiplicity S ((pull n).act (infinity F)) by omega)
    obtain ⟨ps,hp⟩ := mem_filter.mp hp
    rw [inc_change] at hp
    have he' : (forward n).act p = .inl (v ⟨p,ps⟩) := he ⟨p,ps⟩
    rw [he'] at hp
    exact False.elim (infinity_inl _ hp)
  obtain ⟨r,_,rfl⟩ := mem_image.mp h'
  exact ⟨r,rfl⟩

/-- Equality in the odd-secant problem forces a common selected point
on every rich line for all odd orders at least eleven. -/
theorem equality_hub (h : Odd (Fintype.card F)) (hq : 11 ≤ Fintype.card F)
    (S : Finset (PG F)) (size : S.card = Fintype.card F + 2)
    (eq : (oddSecants S).card = 2*Fintype.card F-2) :
    ∃ p ∈ S, ∀ l, 3 ≤ multiplicity S l → multiplicity S l = 3 ∧ Inc l p := by
  obtain ⟨n,hn⟩ := empty_line (by omega) size eq
  choose v hv using fun i : S => finite_chart (hn i.val i.property)
  have inj : Function.Injective v := by
    intro i j e
    apply Subtype.ext
    apply (forward n).act_inj
    rw [hv,hv,e]
  have hm : Fintype.card S = Fintype.card F + 2 := by rw [Fintype.card_coe,size]
  let s := genericShift F
  let P := s.pencil v inj hm
  have ht : (2:RatFunc F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using s.f.injective.ne (odd_char h)
  have exactP : P.odds.card = 2*Fintype.card F-2 := by
    refine le_antisymm ?_ (P.lower_bound ht (odd_order h) h hm)
    rw [← eq]
    refine (s.lift_le v inj hm).trans (card_le_card_of_injOn ((pull n).act ∘ affine) ?_
      ((pull n).act_inj.comp affine_inj).injOn)
    intro l hl
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Function.comp_apply,in_chart S n v hv]
    exact (mem_filter.mp hl).2
  obtain ⟨tr,i,hub⟩ := P.large_hub ht hq hm exactP
  refine ⟨i.val,i.property,?_⟩
  intro l hl
  obtain ⟨r,rfl⟩ := chart_rich n v hv hl
  have e : multiplicity S ((pull n).act (affine r)) = P.wt (s.code r) := by
    rw [in_chart S n v hv,← s.through_code v inj hm]
    rfl
  rw [e] at hl ⊢
  have rich : s.code r ∈ P.rich := P.mem_rich.mpr ⟨mem_image_of_mem _ (mem_univ r.1),hl⟩
  refine ⟨tr _ rich,?_⟩
  have hi := hub _ rich
  change i ∈ (s.pencil v inj hm).through (s.code r) at hi
  rw [s.through_code] at hi
  rw [inc_change,hv,affine_inc]
  exact (mem_filter.mp hi).2

/-- Removing this point gives a (q+1)-arc. -/
theorem equality_arc (h : Odd (Fintype.card F)) (hq : 11 ≤ Fintype.card F)
    (S : Finset (PG F)) (size : S.card = Fintype.card F + 2)
    (eq : (oddSecants S).card = 2*Fintype.card F-2) :
    ∃ p ∈ S, (S.erase p).card = Fintype.card F+1 ∧ ∀ l, multiplicity (S.erase p) l ≤ 2 := by
  obtain ⟨p,hp,hub⟩ := equality_hub h hq S size eq
  refine ⟨p,hp,by rw [card_erase_of_mem hp,size];omega,?_⟩
  intro l
  by_cases hl : 3 ≤ multiplicity S l
  · obtain ⟨c,inc⟩ := hub l hl
    rw [multiplicity,filter_erase,card_erase_of_mem (mem_filter.mpr ⟨hp,inc⟩)]
    exact (show (S.filter (Inc l)).card - 1 ≤ 2 by rw [show (S.filter (Inc l)).card = 3 from c])
  exact (card_le_card (filter_subset_filter (Inc l) (erase_subset p S))).trans
    (show multiplicity S l ≤ 2 by omega)
end OddSecants
