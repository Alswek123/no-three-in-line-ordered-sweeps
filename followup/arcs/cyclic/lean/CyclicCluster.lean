import CyclicChart

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Cross
variable {F K : Type*} [Field F] [Field K] [Fintype F] [Fintype K]

variable {n : ℕ} {rank : K → ℕ} {g : K → F}

omit [Field F] [Field K] in
theorem group (g : K → F) (h : n * Fintype.card F < Fintype.card K) :
    ∃ s : Finset K, n < s.card ∧ ∀ i ∈ s, ∀ j ∈ s, g i = g j := by
  have w : ∃ x, n < (univ.filter (fun i => g i = x)).card := by
    by_contra! m
    have le : ∑ x, (univ.filter (fun i => g i = x)).card ≤ ∑ _ : F, n :=
      sum_le_sum fun x _ => m x
    rw [← card_eq_sum_card_fiberwise (f:=g) (s:=univ) (t:=univ) (fun _ _ => mem_univ _),
      sum_const,card_univ,card_univ,smul_eq_mul,mul_comm] at le
    exact (not_lt.mpr le) h
  obtain ⟨x,hx⟩ := w
  exact ⟨_,hx,fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩

omit [Field K] [Fintype K] in
theorem pick (r : Function.Injective rank) (s : Finset K) (h : n+1 ≤ s.card) :
    ∃ x ∈ s, ∃ t : Finset K, t ⊆ s ∧ n ≤ t.card ∧ ∀ y ∈ t, rank x < rank y := by
  obtain ⟨x,hx,m⟩ := s.exists_min_image rank (card_pos.mp (by omega))
  refine ⟨x,hx,s.erase x,erase_subset x s,?_,?_⟩
  · rw [card_erase_of_mem hx]
    omega
  intro y hy
  obtain ⟨ne,yi⟩ := mem_erase.mp hy
  exact lt_of_le_of_ne (m y yi) (fun e => ne (r e.symm))

abbrev four (rank : K → ℕ) (u v : K → K) :=
  ∃ x y, rank x < rank y ∧ miss u v x y ∧
    ∃ z, rank y < rank z ∧ miss u v x z ∧ miss u v y z ∧
      ∃ t, rank z < rank t ∧ miss u v x t ∧ miss u v y t ∧ miss u v z t
abbrev three (rank : K → ℕ) (u v w : K → K) :=
  ∃ x y, rank x < rank y ∧ miss u v x y ∧ miss u w x y ∧
    ∃ z, rank y < rank z ∧ miss u v x z ∧ miss u v y z ∧
      miss u w x z ∧ miss u w y z

variable {u v w : K → K}

omit [Field F] in
theorem force_four (r : Function.Injective rank) (h : 3*Fintype.card F < Fintype.card K)
    (k : proper u v g) : four rank u v := by
  obtain ⟨s,l,e⟩ := group g h
  obtain ⟨x,xs,a,sa,la,m⟩ := pick r s (n:=3) l
  obtain ⟨y,ya,b,ab,lb,n⟩ := pick r a (n:=2) la
  obtain ⟨z,zb,c,bc,lc,o⟩ := pick r b (n:=1) lb
  obtain ⟨t,tc⟩ := card_pos.mp lc
  have ys := sa ya
  have zs := sa (ab zb)
  have ts := sa (ab (bc tc))
  have xy := m y ya
  have yz := n z zb
  have zt := o t tc
  have aux (i) (hi : i ∈ s) (j) (hj : j ∈ s) (le : rank i < rank j) :=
    k i j (ne_of_apply_ne rank le.ne) (e i hi j hj)
  exact ⟨x,y,xy,aux _ xs _ ys xy,z,yz,aux _ xs _ zs (xy.trans yz),aux _ ys _ zs yz,
    t,zt,aux _ xs _ ts ((xy.trans yz).trans zt),aux _ ys _ ts (yz.trans zt),
    aux _ zs _ ts zt⟩

omit [Field F] in
theorem force_three (r : Function.Injective rank) (h : 2*Fintype.card F < Fintype.card K)
    (k : proper u v g) (k' : proper u w g) : three rank u v w := by
  obtain ⟨s,l,e⟩ := group g h
  obtain ⟨x,xs,a,sa,la,m⟩ := pick r s (n:=2) l
  obtain ⟨y,ya,b,ab,lb,n⟩ := pick r a (n:=1) la
  obtain ⟨z,zb⟩ := card_pos.mp lb
  have ys := sa ya
  have zs := sa (ab zb)
  have xy := m y ya
  have yz := n z zb
  have aux (i) (hi : i ∈ s) (j) (hj : j ∈ s) (le : rank i < rank j) :=
    k i j (ne_of_apply_ne rank le.ne) (e i hi j hj)
  have aux' (i) (hi : i ∈ s) (j) (hj : j ∈ s) (le : rank i < rank j) :=
    k' i j (ne_of_apply_ne rank le.ne) (e i hi j hj)
  exact ⟨x,y,xy,aux _ xs _ ys xy,aux' _ xs _ ys xy,z,yz,
    aux _ xs _ zs (xy.trans yz),aux _ ys _ zs yz,
    aux' _ xs _ zs (xy.trans yz),aux' _ ys _ zs yz⟩

instance [DecidableEq K] (u v : K → K) : Decidable (apart u v) := by
  unfold apart
  infer_instance

instance [DecidableEq K] (u v : K → K) (i j : K) : Decidable (miss u v i j) := by
  unfold miss
  infer_instance

end Cross

end CyclicTriples
