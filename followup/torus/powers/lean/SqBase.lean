import PowPeriod

/-! The prime-square case. A direction paired at every site forces even size. -/
namespace TorusPower
open TorusSix Finset
namespace Square
variable {p : ℕ} {P Q R A B : Pt} {S T : Board} {s t : ℤ}

structure Scheme (p : ℕ) (S : Board) : Prop where
  prime : p.Prime
  odd : 2 < p
  cap : Cap (z p 4) (z p 2) S
  gap : Contracts p S
  inj : Set.InjOn Prod.snd (S : Set Pt)
  rows : S.image Prod.snd = box p 2

lemma from_full (hp : p.Prime) (ho : 2 < p) (h : Full p 2 4) :
    ∃ S, Scheme p S := by
  obtain ⟨S,hv,hc,he⟩ := h
  have hh := cap_iff.mpr hc
  obtain ⟨T,ht,hf,hi,hr⟩ := full_graph hp (by decide) hh he hv
  exact ⟨T,hp,ho,hh.sub ht,hf,hi,hr⟩

lemma Scheme.size (h : Scheme p S) : S.card = p^2 := by
  rw [← card_image_of_injOn h.inj,h.rows,count_box]

lemma Scheme.row_mem (h : Scheme p S) (hP : P ∈ S) : P.2 ∈ box p 2 :=
  h.rows ▸ (mem_image_of_mem Prod.snd hP)

lemma Scheme.odd_mod (h : Scheme p S) : p % 2 = 1 :=
  h.prime.eq_two_or_odd.resolve_left h.odd.ne'

abbrev Shares (p : ℕ) (s t : ℤ) (P Q : Pt) := On (z p 4) (z p 2) P s t Q

lemma rev (e : Shares p s t P Q) : Shares p s t Q P := by
  obtain ⟨u,hx,hy⟩ := e
  refine ⟨-u,?_,?_⟩
  · simpa only [mul_neg,neg_sub] using hx.neg
  · simpa only [mul_neg,neg_sub] using hy.neg

lemma unique (h : Cap (z p 4) (z p 2) S)
    (hP : P ∈ S) (hQ : Q ∈ S) (hR : R ∈ S) (pq : P ≠ Q) (pr : P ≠ R)
    (u : Shares p s t P Q) (v : Shares p s t P R) : Q = R := by
  by_contra ne
  exact h P hP Q hQ R hR pq pr ne ⟨s,t,u,v⟩

def Matched (p : ℕ) (s t : ℤ) (S : Board) : Prop :=
  ∀ P ∈ S, ∃ Q ∈ S, P ≠ Q ∧ Shares p s t P Q

lemma parity (h : Cap (z p 4) (z p 2) S) (hm : Matched p s t S) :
    S.card % 2 = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨P,hP⟩ := he
      obtain ⟨Q,hQ,pq,u⟩ := hm P hP
      have hQ' := mem_erase.mpr (show Q ≠ P ∧ Q ∈ S from ⟨pq.symm,hQ⟩)
      let R := (S.erase P).erase Q
      have hs : R ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hP)
      have pair : Matched p s t R := by
        intro A hA
        obtain ⟨aq,ha⟩ := mem_erase.mp hA
        obtain ⟨ax,ha'⟩ := mem_erase.mp ha
        obtain ⟨B,hB,ab,v⟩ := hm A ha'
        refine ⟨B,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hB⟩⟩,ab,v⟩
        · rintro rfl
          exact ax (unique h hB ha' hP ab.symm pq.symm (rev v) (rev u))
        · rintro rfl
          exact aq (unique h hB ha' hQ ab.symm pq (rev v) u)
      have hd := ih R hs (h.sub hs.1) pair
      have h1 := card_erase_add_one hP
      have h2 := card_erase_add_one hQ'
      unfold R at hd
      omega
    · rw [not_nonempty_iff_eq_empty.mp he]
      decide

lemma Scheme.miss (h : Scheme p S) :
    ∃ P ∈ S, ∀ Q ∈ S, P ≠ Q → ¬ Shares p p 1 P Q := by
  by_contra! hn
  have he := parity h.cap (show Matched p p 1 S from hn)
  rw [h.size,Nat.pow_mod,h.odd_mod] at he
  contradiction

end Square
end TorusPower
