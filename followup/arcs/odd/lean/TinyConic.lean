import TinySupports

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}
variable {a c d e r : PG F}

theorem parab_iff (p : PG F) : p ∈ conic F ↔ parabEq (rep p) := by
  rcases p with ⟨x,y⟩|(_|m)
  · simp [conic,parab,parabEq,rep]
  · simp [conic,parab,parabEq,rep]
  simp [conic,parab,parabEq,rep]

theorem normal_conic (hc : IsConic C) : ∃ T : Projectivity F, C.image T.act = conic F := by
  obtain ⟨L,e⟩ := hc
  let T : Projectivity F :=
    ⟨⟨L,L.injective,fun a v => L.map_smul a v⟩,fun v w => L.map_add v w⟩
  refine ⟨T,?_⟩
  ext p
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective T.act_inj p
  rw [image_iff _ T.act_inj,e,parab_iff]
  obtain ⟨k,hk,he⟩ := T.act_scale x
  rw [he,scale_parab hk]

theorem conic_data (ht : (2:F) ≠ 0) (hc : IsConic C) :
    C.card = Fintype.card F+1 ∧ Arc C ∧ (oddSecants C).card = Fintype.card F+1 := by
  obtain ⟨T,e⟩ := normal_conic hc
  refine ⟨?_,?_,?_⟩
  · rw [← card_image_of_injective _ T.act_inj,e,conic_size]
  · intro l
    obtain ⟨x,rfl⟩ := Finite.surjective_of_injective T.pullback.act_inj l
    rw [← T.multi,e]
    exact arc_conic ht x
  rw [← T.invariant,e,odd_conic_card ht]

theorem toggle_one (ht : (2:F) ≠ 0) (hc : IsConic C) (hp : p ∉ C) :
    (oddSecants (insert p C)).card + 2*(tangents C p).card = 2*(Fintype.card F+1) := by
  have e := delta_size (oddSecants C) (linePoints p)
  obtain ⟨_,arc,t⟩ := conic_data ht hc
  have h : oddSecants C ∩ linePoints p = tangents C p := by
    ext l
    have k := arc l
    simp only [mem_inter,mem_line,oddSecants,tangents,mem_filter,mem_univ,true_and]
    rw [inc_swap (x:=p),and_comm]
    have u : Odd (multiplicity C l) ↔ multiplicity C l = 1 := by
      rcases (show multiplicity C l=0 ∨ multiplicity C l=1 ∨ multiplicity C l=2 by omega)
        with k|k|k <;> rw [k] <;> decide
    rw [u]
  rw [← odd_add hp,h,t,line_card] at e
  omega

def Standard (S : Finset (PG F)) :=
  ∃ C : Finset (PG F), ∃ p : PG F, S = insert p C ∧ p ∉ C ∧
      IsConic C ∧ (tangents C p).card = 2

theorem Standard.best (h : Standard S) (odd : Odd (Fintype.card F)) : Opt S ∧ Hub S := by
  obtain ⟨C,p,rfl,off,con,t⟩ := h
  obtain ⟨size,arc,_⟩ := conic_data (odd_char odd) con
  have e := toggle_one (odd_char odd) con off
  refine ⟨⟨odd,by rw [card_insert_of_not_mem off,size],by omega⟩,
    ⟨p,mem_insert_self ..,fun l h => ?_⟩⟩
  rw [mult_insert off] at h ⊢
  have k := arc l
  split at h <;> rename_i n
  · rw [if_pos n]; exact ⟨by omega,n⟩
  omega

omit [Fintype F] in
theorem Hub.small (h : Hub S) (l : PG F) : multiplicity S l ≤ 3 := by
  obtain ⟨p,_,e⟩ := h
  by_cases b : 3 ≤ multiplicity S l
  · exact (e _ b).1.le
  omega

theorem Opt.triples (h : Opt S) (m : ∀ l, multiplicity S l ≤ 3) :
    2*Larger.triples S = Fintype.card F-1 := by
  have b := (triple_exact (a:=1) (by decide) (.inl rfl) h.1 S h.2.1).mpr
    ⟨by rw [h.2.2,target];omega,m⟩
  simpa only [one_mul] using b

theorem Hub.standard (h : Hub S) (o : Opt S) : Standard S := by
  have q := odd_order o.1
  have t := o.triples h.small
  obtain ⟨n,hn⟩ := triple_gap (a:=1) q S o.2.1 (by rw [one_mul,t])
  obtain ⟨p,hp,hub⟩ := h
  have size : (S.erase p).card = Fintype.card F+1 := by rw [card_erase_of_mem hp,o.2.1];omega
  have arc (l) : multiplicity (S.erase p) l ≤ 2 := by
    by_cases hl : 3 ≤ multiplicity S l
    · obtain ⟨c,ip⟩ := hub l hl
      rw [multiplicity,filter_erase,card_erase_of_mem (mem_filter.mpr ⟨hp,ip⟩)]
      change multiplicity S l-1 ≤ 2
      omega
    exact (card_le_card (filter_subset_filter (Inc l) (erase_subset p S))).trans
      (show multiplicity S l ≤ 2 by omega)
  have emp (x) (hx : x ∈ S.erase p) : ¬Inc n x := by
    intro i
    have z : 0 < multiplicity S n :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨(mem_erase.mp hx).2,i⟩⟩
    omega
  have con := chart_conic o.1 _ size arc n emp
  have u := toggle_one (p:=p) (odd_char o.1) con (by simp)
  rw [insert_erase hp,o.2.2] at u
  exact ⟨_,p,(insert_erase hp).symm,by simp,con,by omega⟩

end Small

end OddSecants
