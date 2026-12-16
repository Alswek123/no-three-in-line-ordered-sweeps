import CyclicEightLocal
import CyclicPair

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


variable {I R : Type*} [CommRing R]
def Safe (v : I → R × R) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (v i) (v j) (v k) ≠ 0

namespace Eight
variable [Fintype I]

-- Five active labels after the three fixed points would be impossible.
omit [Fintype I] in
theorem active_limit {v : I → Pt} (h : Safe v)
    (S : Finset I)
    (elig : ∀ i ∈ S, allowed (v i) ∧ active (v i))
    (meet : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → pair (v i) (v j)) : S.card ≤ 4 := by
  by_contra! size
  have lt : (univ : Finset (Fin 3)).card < S.card := by simp;omega
  obtain ⟨i,hi,j,hj,ij,e⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (f:=fun k => color (v k)) lt (fun _ _ => mem_univ _)
  let s := (S.erase i).erase j
  have hn (k : I) (hk : k ∈ s) : k ≠ j ∧ k ≠ i ∧ k ∈ S := by
    simpa only [s,mem_erase] using hk
  have big : 2 < s.card := by
    unfold s
    rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,hj⟩),card_erase_of_mem hi]
    omega
  have same (k : I) (hk : k ∈ s) : color (v k) = target (v i) (v j) := by
    obtain ⟨kj,ki,km⟩ := hn k hk
    exact (local_rule _ (elig i hi).1 (elig i hi).2 _ (elig j hj).1 (elig j hj).2
      e (meet i hi j hj ij) _ (elig k km).1 (elig k km).2 (h i j k ij ki.symm kj.symm)).1
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp big
  have am := (hn a ha).2.2
  have bm := (hn b hb).2.2
  have cm := (hn c hc).2.2
  exact (local_rule _ (elig a am).1 (elig a am).2 _ (elig b bm).1 (elig b bm).2
    ((same a ha).trans (same b hb).symm) (meet a am b bm ab) _
    (elig c cm).1 (elig c cm).2 (h a b c ab ac bc)).2 ((same c hc).trans (same a ha).symm)

theorem normalized_limit {v : I → Pt} (h : Safe v)
    (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : v a = base0) (hb : v b = base1) (hc : v c = base2) :
    Fintype.card I ≤ 8 := by
  let S := ((univ.erase a).erase b).erase c
  have n (i : I) (hi : i ∈ S) : i ≠ c ∧ i ≠ b ∧ i ≠ a := by
    simpa only [S,mem_erase,mem_univ,and_true] using hi
  have ok (i : I) (hi : i ∈ S) : allowed (v i) := by
    obtain ⟨ic,ib,ia⟩ := n i hi
    unfold allowed
    rw [← ha,← hb,← hc]
    exact ⟨h a b i ab ia.symm ib.symm,h a c i ac ia.symm ic.symm,
      h b c i bc ib.symm ic.symm⟩
  have m (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) (ij : i ≠ j) : pair (v i) (v j) := by
    obtain ⟨ic,ib,ia⟩ := n i hi
    obtain ⟨jc,jb,ja⟩ := n j hj
    unfold pair
    rw [← ha,← hb,← hc]
    exact ⟨h a i j ia.symm ja.symm ij,h b i j ib.symm jb.symm ij,h c i j ic.symm jc.symm ij⟩
  have count : S.card = Fintype.card I - 3 := by
    unfold S
    rw [card_erase_of_mem (by simp [ac.symm,bc.symm]),card_erase_of_mem
      (by simp [ab.symm]),card_erase_of_mem (mem_univ a),card_univ]
    omega
  by_cases all : ∀ i ∈ S, active (v i)
  · have := active_limit h S (fun i hi => ⟨ok i hi,all i hi⟩) m
    omega
  push_neg at all
  obtain ⟨i,hi,fail⟩ := all
  have t : (S.erase i).card ≤ 4 := by
    apply active_limit h
    · intro j hj
      obtain ⟨ji,js⟩ := mem_erase.mp hj
      exact ⟨ok j js,one_idle _ (ok i hi) fail _ (ok j js) (m i hi j js ji.symm)⟩
    exact fun x hx y hy => m x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
  rw [card_erase_of_mem hi] at t
  omega
end Eight

end CyclicTriples
