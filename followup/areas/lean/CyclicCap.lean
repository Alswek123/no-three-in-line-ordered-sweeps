import CyclicPair

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


variable {I F : Type*} [Fintype I] [Field F] [Fintype F]

/-- No determinant-zero triple, with individual labels. -/
def Cap (v : I → F × F) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (v i) (v j) (v k) ≠ 0

namespace Cap
variable {v : I → F × F} (a : Cap v)
include a

omit [Fintype F] in
theorem few (l : AffLine F) : (affThrough v l).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp h
  exact a i j k ij ik jk (det_line (l:=l) (v:=v) (i:=i) (j:=j) (k:=k)
    (mem_aff.mp hi) (mem_aff.mp hj) (mem_aff.mp hk))

omit [Fintype F] in
theorem inj (big : 2 < Fintype.card I) : Function.Injective v := by
  intro i j e
  by_contra ij
  obtain ⟨k,hk,kj⟩ := exists_mem_ne (s:=univ.erase i)
    (by rw [card_erase_of_mem (mem_univ _),card_univ];omega) j
  exact a i j k ij (mem_erase.mp hk).1.symm kj.symm (by simp [det,e])

omit [Fintype F] in
theorem distinct (i : I) : Set.InjOn (fun k => Oval.dir (v i) (v k))
    (↑(univ.erase i) : Set I) := by
  intro j hj k hk e
  by_contra jk
  apply a i j k (mem_erase.mp hj).1.symm (mem_erase.mp hk).1.symm jk
  let d := Oval.dir (v i) (v j)
  refine det_line (l:=(d,intercept d (v i))) (v:=v) (i:=i) (j:=j) (k:=k)
    rfl (Oval.dir_spec _ _).symm ?_
  change intercept (Oval.dir (v i) (v j)) (v k) =
    intercept (Oval.dir (v i) (v j)) (v i)
  change Oval.dir (v i) (v j) = Oval.dir (v i) (v k) at e
  rw [e]
  exact (Oval.dir_spec _ _).symm

theorem bound (odd : Odd (Fintype.card F)) :
    Fintype.card I ≤ Fintype.card F + 1 := by
  by_contra! big
  have onto (i : I) : (univ.erase i).image (fun k => Oval.dir (v i) (v k)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn (a.distinct i),card_erase_of_mem (mem_univ _),
      card_univ,card_univ,Fintype.card_option]
    omega
  have parity (b : F) : Even (affThrough v (none,b)).card := by
    have f := a.few (none,b)
    rcases Nat.eq_zero_or_pos (affThrough v (none,b)).card with z|z
    · rw [z]; exact Even.zero
    obtain ⟨i,hi⟩ := card_pos.mp z
    have t : none ∈ (univ.erase i).image (fun k => Oval.dir (v i) (v k)) := by
      rw [onto]; exact mem_univ _
    obtain ⟨j,hj,dir⟩ := mem_image.mp t
    have eq := Oval.dir_spec (v i) (v j)
    rw [dir] at eq
    have m : j ∈ affThrough v (none,b) :=
      mem_aff.mpr (eq.symm.trans (mem_aff.mp hi))
    have l := one_lt_card.mpr ⟨j,m,i,hi,(mem_erase.mp hj).1⟩
    exact ⟨1,by omega⟩
  have ev : Even (Fintype.card I) := by
    rw [← card_univ,card_eq_sum_card_fiberwise (f:=fun i => (v i).1)
      (t:=univ) (fun _ _ => mem_univ _)]
    exact even_sum _ (fun b _ => parity b)
  have z : 0 < (univ : Finset I).card := by rw [card_univ];omega
  obtain ⟨i,_⟩ := card_pos.mp z
  have c := congrArg Finset.card (onto i)
  rw [card_image_of_injOn (a.distinct i),card_erase_of_mem (mem_univ _),
    card_univ,card_univ,Fintype.card_option] at c
  obtain ⟨_,u⟩ := odd
  obtain ⟨_,w⟩ := ev
  omega

theorem arc (odd : Odd (Fintype.card F))
    (eq : Fintype.card I = Fintype.card F + 1) : Oval.Arc v :=
  ⟨eq,a.inj (by have := odd_order odd;omega),a.few⟩
end Cap

end CyclicTriples
