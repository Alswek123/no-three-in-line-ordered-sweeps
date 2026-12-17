import AreaCounts

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable [Fintype I] [Field F] [Fintype F] {v : I → F × F}

theorem thin_pencil
    (h : ∀ l, (affThrough v l).card ≤ 4)
    (big : 3*Fintype.card F+1 ≤ Fintype.card I) (i : I) :
    (∑ d, (4 - (cut v (v i) d).card)) ≤ 3 := by
  have b := pencil_loss (v:=v) (O:=v i) (t:=4) (fun d => h _)
  have r : 1 ≤ (fiber v (v i)).card := card_pos.mpr ⟨i,mem_fiber.mpr rfl⟩
  have := Nat.mul_le_mul_left (Fintype.card F) r
  omega

theorem few_twos (h : ∀ l, (affThrough v l).card ≤ 4)
    (big : 3*Fintype.card F+1 ≤ Fintype.card I) (i : I) :
    (load2 v i).card ≤ 1 := by
  have b := thin_pencil h big i
  by_contra! t
  obtain ⟨l,hl,r,hr,ne⟩ := one_lt_card.mp t
  have e (a : AffLine F) (ha : a ∈ load2 v i) :
      (cut v (v i) a.1).card = 2 ∧ intercept a.1 (v i) = a.2 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    have ha2 := mem_aff.mp h2
    unfold cut
    rw [ha2]
    exact ⟨(mem_filter.mp h1).2,rfl⟩
  have u := e _ hl
  have w := e _ hr
  have d : l.1 ≠ r.1 := by
    intro eq
    apply ne
    exact Prod.ext eq (u.2.symm.trans ((congrArg (fun x => intercept x (v i)) eq).trans w.2))
  have t1 := sum_le_sum_of_subset_of_nonneg
    (f:=fun x => 4 - (cut v (v i) x).card) (subset_univ {l.1,r.1}) (fun _ _ _ => Nat.zero_le _)
  have c := t1.trans b
  simp [d,u.1,w.1] at c

theorem thin_inj (h : ∀ l, (affThrough v l).card ≤ 4)
    (big : 3*Fintype.card F+1 ≤ Fintype.card I) (f : 4 ≤ Fintype.card F) :
    Function.Injective v := by
  intro i j eq
  by_contra ij
  have b := pencil_loss (v:=v) (O:=v i) (t:=4) (fun d => h _)
  have := Nat.mul_le_mul_left (Fintype.card F) (fiber_at_least_two ij eq)
  omega

theorem charge_twos {w : I → K} (a : Isolates w v)
    (u : ∀ i, (load2 v i).card ≤ 1) (i : I) :
    (fiber w (w i)).card ≤ 1+(load2 v i).card := by
  have e (j : I) (hj : j ∈ fiber w (w i)) (ij : i ≠ j) :
      ∃ l ∈ load2 v i, j ∈ affThrough v l := by
    obtain ⟨l,hl⟩ := a i j ij (mem_fiber.mp hj).symm
    exact ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simp [hl,ij]⟩,
      by simp [hl]⟩,by simp [hl]⟩
  by_cases ex : ∃ j ∈ fiber w (w i), i ≠ j
  · obtain ⟨j,hj,ij⟩ := ex
    obtain ⟨l,hl,_⟩ := e _ hj ij
    have sub : fiber w (w i) ⊆ affThrough v l := by
      intro k hk
      by_cases ik : i = k
      · subst k;exact (mem_filter.mp hl).2
      obtain ⟨r,hr,hrk⟩ := e _ hk ik
      rwa [card_le_one.mp (u i) r hr l hl] at hrk
    have h1 := card_pos.mpr ⟨l,hl⟩
    have h2 := (mem_filter.mp (mem_filter.mp hl).1).2
    exact (card_le_card sub).trans (by omega)
  have sub : fiber w (w i) ⊆ {i} := by
    intro j hj
    exact mem_singleton.mpr (Classical.byContradiction (fun ne => ex ⟨j,hj,Ne.symm ne⟩))
  exact (card_le_card sub).trans (by simp)

end LatticeAreas
