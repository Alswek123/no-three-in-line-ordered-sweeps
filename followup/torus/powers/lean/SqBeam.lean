import SqFar
/-! A line seen modulo the first three powers in the long coordinate. -/
namespace TorusPower
open TorusSix Finset
namespace Square
variable {p : ℕ} {P Q R A B : Pt} {S T : Board} {s t : ℤ}


noncomputable def beam (S : Board) (p : ℕ) (P : Pt) (t : ℤ) : Board := by
  classical
  exact S.filter (Hit p 3 t P)

lemma beam_mem : Q ∈ beam S p P t ↔ Q ∈ S ∧ Hit p 3 t P Q := by
  classical
  exact mem_filter

lemma cbeam : cell S p P ⊆ beam S p P t :=
  fun _ e => beam_mem.mpr ⟨bsub (csub e),cell_hit e t⟩

lemma beam_sub : beam S p P t ⊆ groupX S p P :=
  fun _ e => gmem.mpr ⟨(beam_mem.mp e).1,(beam_mem.mp e).2.x2⟩

lemma beam_eq (he : Q ∈ beam S p P t) : beam S p Q t = beam S p P t := by
  have e := (beam_mem.mp he).2
  ext x
  rw [beam_mem,beam_mem]
  exact ⟨fun u => ⟨u.1,e.trans u.2⟩,fun u => ⟨u.1,e.symm.trans u.2⟩⟩

lemma outside_row (he : Q ∈ beam S p P t) (hn : Q ∉ cell S p P) :
    ¬ (p:ℤ) ∣ Q.2-P.2 := by
  obtain ⟨hQ,eq⟩ := beam_mem.mp he
  exact fun e => hn (cmem.mpr ⟨bmem.mpr ⟨hQ,e⟩,eq.x3 e⟩)

lemma strand (hp : p.Prime) (he : Q ∈ beam S p P t) (hn : Q ∉ cell S p P) :
    ∃ s ∈ lifts p t, Hit p 4 s P Q := by
  have d := outside_row he hn
  have e := (beam_mem.mp he).2
  obtain ⟨s,hs,hu⟩ := far_exist hp e.x2 d
  exact ⟨s,lmem.mpr ⟨hs,hit_residue hp d hu e⟩,hu⟩

lemma beam_ub (h : Scheme p S) (hP : P ∈ S) (t : ℤ) :
    (beam S p P t).card ≤ p+(cell S p P).card := by
  let H := beam S p P t \ cell S p P
  have sub : H ⊆ S := fun _ he => (beam_mem.mp (mem_sdiff.mp he).1).1
  have nc : P ∉ H := fun e => (mem_sdiff.mp e).2 (selfC hP)
  have h1 : ∀ Q ∈ H, 1 ≤ (slots p (lifts p t) (far p) P Q).card := by
    intro Q e
    obtain ⟨s,hs,hu⟩ := strand h.prime (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
    exact card_pos.mpr ⟨s,smem.mpr ⟨hs,shares_far.mpr hu⟩⟩
  have b := (lower_count h hP sub (empty_subset S) nc (by simp) (disjoint_empty_right _)
    h1 (by simp)).1
  rw [card_empty,mul_zero,add_zero,lifts_card h.prime] at b
  rw [← card_sdiff_add_card_eq_card (cbeam (S:=S) (p:=p) (P:=P) (t:=t))]
  exact Nat.add_le_add_right b _

lemma isolated (h : Scheme p S) (hP : P ∈ S) (e : Q ∈ cell S p P) (ne : P ≠ Q)
    (hu : Hit p 4 t P Q) : beam S p P t = cell S p P := by
  apply Subset.antisymm _ cbeam
  intro R hR
  by_contra hn
  obtain ⟨s,hs,he⟩ := strand h.prime hR hn
  have hy := (bmem.mp (csub e)).2
  have hh := hu.exact_move (lmem.mp hs).2 hy
  have nr : P ≠ R := by rintro rfl; exact hn (selfC hP)
  have eq := unique h.cap hP (bsub (csub e)) (beam_mem.mp hR).1 ne nr
    (shares_far.mpr hh) (shares_far.mpr he)
  exact hn (eq ▸ e)

end Square
end TorusPower
