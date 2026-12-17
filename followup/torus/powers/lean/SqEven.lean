import SqTight
import SqBeam
/-! A tight site in a cell and a larger residue line. -/
namespace TorusPower
open TorusSix Finset
namespace Square
variable {p : ℕ} {P Q R A B : Pt} {S T : Board} {s t : ℤ}


lemma beam_lb (h : Scheme p S) (hP : P ∈ S) (ht : Tight p S P)
    (he : R ∈ beam S p P t) (hn : R ∉ cell S p P) :
    p+(cell S p P).card ≤ (beam S p P t).card := by
  classical
  have chosen (s : ℤ) (hs : s ∈ lifts p t) :
      ∃ Q ∈ beam S p P t \ cell S p P, Hit p 4 s P Q := by
    obtain ⟨hm,hd⟩ := lmem.mp hs
    obtain ⟨Q,hQ,ne,e⟩ := Tight.match_all h hP ht hm
    have hq := e.red.weaken (s:=t) (by simpa using dvd_neg.mpr hd)
    have u := (beam_mem.mp he).2.weaken hd
    refine ⟨Q,mem_sdiff.mpr ⟨beam_mem.mpr ⟨hQ,hq⟩,?_⟩,e⟩
    intro e'
    have ee : R ∈ beam S p P s := beam_mem.mpr ⟨(beam_mem.mp he).1,u⟩
    rw [isolated h hP e' ne e] at ee
    exact hn ee
  let F (s : ℤ) : Pt := if e : s ∈ lifts p t then Classical.choose (chosen s e) else P
  have f (s : ℤ) (hs : s ∈ lifts p t) :
      F s ∈ beam S p P t \ cell S p P ∧ Hit p 4 s P (F s) := by
    simp only [F,dif_pos hs]
    exact Classical.choose_spec (chosen s hs)
  have hi : Set.InjOn F (lifts p t : Set ℤ) := by
    intro s hs u hu e
    obtain ⟨me,he'⟩ := f s hs
    have ex := (f u hu).2
    rw [← e] at ex
    exact unique_hit h.prime
      (outside_row (mem_sdiff.mp me).1 (mem_sdiff.mp me).2) he' ex
      (lmem.mp hs).1 (lmem.mp hu).1
  have hc := card_le_card_of_injOn F (fun s e => (f s e).1) hi
  rw [lifts_card h.prime] at hc
  rw [← card_sdiff_add_card_eq_card (cbeam (S:=S) (p:=p) (P:=P) (t:=t))]
  exact Nat.add_le_add_right hc _

lemma even_beam (h : Scheme p S) (hm : t ∈ box p 2)
    (ht : ∀ Q ∈ beam S p P t, Tight p S Q) :
    (beam S p P t).card % 2 = 0 := by
  have sub : beam S p P t ⊆ S := fun _ e => (beam_mem.mp e).1
  apply parity (s:=z p 2*t) (t:=1) (h.cap.sub sub)
  intro Q hQ
  obtain ⟨R,hR,ne,e⟩ := Tight.match_all h (sub hQ) (ht Q hQ) hm
  exact ⟨R,beam_mem.mpr ⟨hR,(beam_mem.mp hQ).2.trans e.red⟩,ne,shares_far.mpr e⟩

lemma even_cell (h : Scheme p S) (hP : P ∈ S) (ht : Tight p S P) :
    (cell S p P).card % 2 = 0 := by
  obtain ⟨Q,hQ,ne⟩ := interior h hP ht
  obtain ⟨t,hu⟩ := card_pos.mp (lt_of_lt_of_le h.prime.pos (far_many h hP hQ ne))
  obtain ⟨hm,he⟩ := smem.mp hu
  have e := isolated h hP hQ ne (shares_far.mp he)
  rw [← e]
  apply even_beam h hm
  intro U hU
  rw [e] at hU
  exact tight_same h hP hU ht

end Square
end TorusPower
