import SqHit
/-! The terminal count and its saturation rule. -/
namespace TorusPower
open TorusSix Finset
namespace Square
variable {p : ℕ} {P Q R A B : Pt} {S T : Board} {s t : ℤ}


lemma far_many (h : Scheme p S) (hP : P ∈ S) (e : Q ∈ cell S p P) (ne : P ≠ Q) :
    p ≤ (slots p (box p 2) (far p) P Q).card := by
  obtain ⟨hb,hx⟩ := cmem.mp e
  obtain ⟨hQ,hy⟩ := bmem.mp hb
  have hn := row_order h hP hQ ne
  obtain ⟨u,ey,hu⟩ := exact_factor (j:=1) (p:=p) (by simpa [z] using hy) hn
  obtain ⟨v,ex⟩ := hx
  obtain ⟨W,hw,hW⟩ := many_roots (p:=p) (j:=1) (a:=2) (y:=v) h.prime (by decide) hu
  rw [pow_one] at hw
  refine hw.ge.trans (card_le_card ?_)
  intro t ht
  obtain ⟨hm,eq,_⟩ := hW t ht
  refine smem.mpr ⟨hm,shares_far.mpr ?_⟩
  rw [Hit,ex,ey,mul_assoc,mul_left_comm t]
  have k := Int.ModEq.mul_left' (c:=z p 2) (scale_eq (a:=2) (by decide) eq)
  rw [← prod] at k
  rw [show z p 3 = z p 2*z p 1 from prod p 2 1,mul_assoc (z p 2) (z p 1) v]
  exact k

lemma Scheme.far (h : Scheme p S) (hP : P ∈ S) :
    Count p S P (box p 2) (Square.far p) (far_count p S P) := by
  apply lower_count h hP (Subset.trans sdiff_subset gsub)
    (Subset.trans (erase_subset _ _) (Subset.trans csub bsub))
    (fun e => (mem_sdiff.mp e).2 (selfB hP)) (fun e => (mem_erase.mp e).1 rfl)
  · exact disjoint_left.mpr fun _ h1 h2 =>
      (mem_sdiff.mp h1).2 (csub (mem_erase.mp h2).2)
  · intro Q hQ
    obtain ⟨e,n⟩ := mem_sdiff.mp hQ
    obtain ⟨ht,hn⟩ := gmem.mp e
    obtain ⟨t,hm,hu⟩ := far_exist h.prime hn (fun y => n (bmem.mpr ⟨ht,y⟩))
    exact card_pos.mpr ⟨t,smem.mpr ⟨hm,shares_far.mpr hu⟩⟩
  · intro Q hQ
    exact far_many h hP (mem_erase.mp hQ).2 (mem_erase.mp hQ).1.symm

def Tight (p : ℕ) (S : Board) (P : Pt) : Prop := p^2 ≤ far_count p S P

lemma Tight.match_all (h : Scheme p S) (hP : P ∈ S) (he : Tight p S P)
    (ht : t ∈ box p 2) : ∃ Q ∈ S, P ≠ Q ∧ Hit p 4 t P Q := by
  obtain ⟨Q,hQ,ne,e⟩ := (h.far hP).2 (by rw [count_box]; exact he) t ht
  exact ⟨Q,hQ,ne,shares_far.mp e⟩

lemma far_formula (h : Scheme p S) (hP : P ∈ S) :
    far_count p S P + p+p = (groupX S p P).card + p*(cell S p P).card := by
  have hg := card_sdiff_add_card_eq_card (h.bsubg hP)
  have hc := card_erase_add_one (selfC (p:=p) hP)
  rw [h.bsize] at hg
  unfold far_count
  rw [← hg,← hc,Nat.mul_add,Nat.mul_one]
  omega

lemma near_formula (h : Scheme p S) (P : Pt) :
    near_count p S P + (groupX S p P).card + p*(cell S p P).card = p^2+p^2 := by
  have hg := card_sdiff_add_card_eq_card (gsub (p:=p) (P:=P) (S:=S))
  have hc := card_sdiff_add_card_eq_card (csub (p:=p) (P:=P) (S:=S))
  rw [h.size] at hg
  rw [h.bsize] at hc
  have e := congrArg (fun n => p*n) hc
  dsimp only at e
  rw [mul_add,← sq] at e
  unfold near_count
  omega

lemma tight_same (h : Scheme p S) (hP : P ∈ S) (e : Q ∈ cell S p P)
    (ht : Tight p S P) : Tight p S Q := by
  have hg := h.bsubg hP (csub e)
  have a := far_formula h hP
  have b := far_formula h (gsub hg)
  rw [eq_g hg,eq_c e] at b
  unfold Tight at *
  omega

end Square
end TorusPower
