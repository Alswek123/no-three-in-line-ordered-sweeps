import CubePeak

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

structure Pattern (S : Board) (a : V) : Prop where
  count : S.card = 21
  full : ∃ d, (strip S d a).card = 9
  sizes : ∀ d, (strip S d a).card = 3 ∨ (strip S d a).card = 7 ∨ (strip S d a).card = 9

theorem pattern (h : Large S) (ha : Peak S a) : Pattern S a := by
  have m := peak_three h ha
  have n := h.big
  have g := total S a
  have six (d : J) : (rest S d a).card ≤ 6 := by
    have i := strip_add S d a
    have j := strip_bound h.max d a
    omega
  have s := peak_simple h ha
  by_cases bad : ∃ d x, 3 ≤ (site S d a x).card
  · obtain ⟨d,x,e⟩ := bad
    have i := stop_three h.cap s e
    have j := six none
    have k := six (some 0)
    have l := six (some 1)
    have t := six (some (-1))
    rw [jsum] at g
    have eq : S.card = 21 := by
      rcases d with _|d
      · omega
      · rcases tri d with rfl|rfl|rfl <;> omega
    have high (v : J) (f : v ≠ d) : (strip S v a).card = 9 := by
      have a' := strip_add S v a
      rcases d with _|d <;> rcases v with _|v
      · exact (f rfl).elim
      · rcases tri v with rfl|rfl|rfl <;> omega
      · rcases tri d with rfl|rfl|rfl <;> omega
      · rcases tri d with rfl|rfl|rfl <;> rcases tri v with rfl|rfl|rfl <;> first | exact (f rfl).elim | omega
    refine ⟨eq,?_,?_⟩
    · by_cases f : none = d
      · exact ⟨some 0,high _ (by rw [← f];simp)⟩
      · exact ⟨none,high _ f⟩
    · intro v
      by_cases f : v = d
      · subst v
        left
        have e' := strip_add S d a
        omega
      · exact Or.inr (Or.inr (high _ f))
  obtain ⟨p,q,r,pq,pr,qr,e⟩ := card_eq_three.mp m
  have hp : p ∈ cell S a := by rw [e];simp
  have hq : q ∈ cell S a := by rw [e];simp
  have hr : r ∈ cell S a := by rw [e];simp
  have pair {p q : Pt} (hp : p ∈ cell S a) (hq : q ∈ cell S a) (n : p ≠ q) :
      ∃ d, (rest S d a).card ≤ 4 ∧ B (Z d p) = B (Z d q) := by
    obtain ⟨d,hd⟩ := direction (mid p) (mid q)
    have k := (eq_mid d ((in_box.mp hp).2.trans (in_box.mp hq).2.symm)).mpr hd
    have l : 2 ≤ (site S d a (B (Z d p))).card :=
      dbl (sure hp) (in_box.mpr ⟨hq,k.symm⟩) n
    exact ⟨d,pair_four h ha l,k⟩
  obtain ⟨i,hi,ei⟩ := pair hp hq pq
  obtain ⟨j,hj,ej⟩ := pair hp hr pr
  obtain ⟨k,hk,ek⟩ := pair hq hr qr
  have no (d : J) (f : B (Z d p) = B (Z d q)) (l : B (Z d p) = B (Z d r)) : False := by
    apply bad
    refine ⟨d,B (Z d p),?_⟩
    exact triple (sure hp) (in_box.mpr ⟨hq,f.symm⟩) (in_box.mpr ⟨hr,l.symm⟩) pq pr qr
  have ij : i ≠ j := by rintro rfl;exact no _ ei ej
  have ik : i ≠ k := by rintro rfl;exact no _ ei (ei.trans ek)
  have jk : j ≠ k := by rintro rfl;exact no _ (ej.trans ek.symm) ej
  obtain ⟨l,il,jl,kl,sl⟩ := sum_four (fun d => (rest S d a).card) ij ik jk
  have hl := six l
  have u := strip_add S i a
  have v := strip_add S j a
  have w := strip_add S k a
  have b' := strip_add S l a
  refine ⟨by omega,⟨l,by omega⟩,?_⟩
  intro d
  by_cases di : d = i
  · subst d;omega
  by_cases dj : d = j
  · subst d;omega
  by_cases dk : d = k
  · subst d;omega
  have a4 : ({l,i,j,k}:Finset J) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_not_mem (by simp [Ne.symm il,Ne.symm jl,Ne.symm kl]),
      (card_eq_three.mpr ⟨_,_,_,ij,ik,jk,rfl⟩ : ({i,j,k}:Finset J).card = 3),card_univ,jCard]
  have dl : d = l := by
    have t : d ∈ ({l,i,j,k}:Finset J) := by rw [a4];simp
    simpa [di,dj,dk] using t
  subst d
  omega

end Cube27
