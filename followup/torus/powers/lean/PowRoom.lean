import PowGraph
import PowRoots
import Mathlib.Order.Interval.Finset.Nat
/-!
The directions used by neighbors in a contracting graph.
A label records a depth l and a coefficient t. At l=k include all
coefficients, with only p-divisible coefficients when k=0.
-/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


abbrev Label := ℕ × ℤ

def pool (p a k : ℕ) : Finset Label :=
  (Icc 1 k ×ˢ units p a) ∪ ({k} ×ˢ mult p a)

def generator (p k : ℕ) (l : Label) : Pt :=
  if l.1 < k then (z p l.1,l.2) else (z p k*l.2,1)

lemma pool_size (hp : p.Prime) (ha : 0 < a) (k : ℕ) :
    (pool p a k).card ≤ (k*(p-1)+1)*p^(a-1) := by
  apply (card_union_le _ _).trans
  rw [card_product,card_product,card_singleton,count_mult hp ha,count_units hp ha,
    Nat.card_Icc,Nat.add_sub_cancel,add_mul,one_mul,mul_assoc]

noncomputable def room (p a k : ℕ) (P Q : Pt) : Finset Label := by
  classical
  exact (pool p a k).filter fun l =>
    On (z p (a+k)) (z p a) P (generator p k l).1 (generator p k l).2 Q

lemma room_mem {l : Label} :
    l ∈ room p a k P Q ↔ l ∈ pool p a k ∧
      On (z p (a+k)) (z p a) P (generator p k l).1 (generator p k l).2 Q := by
  classical
  exact mem_filter

lemma pool_last {t : ℤ} (ht : t ∈ box p a) (hk : k = 0 → (p:ℤ) ∣ t) :
    (k,t) ∈ pool p a k := by
  by_cases h : (p:ℤ) ∣ t
  · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨ht,h⟩⟩)
  · have hk' : k ≠ 0 := mt hk h
    exact mem_union_left _ (mem_product.mpr
      ⟨mem_Icc.mpr ⟨by change 1 ≤ k; omega,le_rfl⟩,mem_units.mpr ⟨ht,h⟩⟩)

lemma scale_eq {x y : ℤ} (hj : j ≤ a) (e : x ≡ y [ZMOD z p (a-j)]) :
    z p j*x ≡ z p j*y [ZMOD z p a] := by
  have h := Int.ModEq.mul_left' (c:=z p j) e
  rwa [zsub p hj] at h

lemma scale_order (hp : p.Prime) {u : ℤ} (h : z p (j+1) ∣ z p j*u) : (p:ℤ) ∣ u := by
  rw [z_add1] at h
  obtain ⟨w,hw⟩ := h
  exact ⟨w,mul_left_cancel₀ (pos hp j).ne' (by rwa [← mul_assoc])⟩

lemma count_last (hp : p.Prime) (hj : j < a) {u v : ℤ}
    (hy : Q.2-P.2 = z p j*u) (hu : ¬ (p:ℤ) ∣ u)
    (hx : Q.1-P.1 = z p k*(z p j*v)) (h0 : k = 0 → (p:ℤ) ∣ v) :
    p^j ≤ (room p a k P Q).card := by
  obtain ⟨W,hw,he⟩ := many_roots (y:=v) hp hj hu
  rw [← hw]
  apply card_le_card_of_injOn (fun t : ℤ => (k,t))
  · intro t ht
    obtain ⟨hm,eq,hd⟩ := he t ht
    have H := Int.ModEq.mul_left' (c:=z p k) (scale_eq hj.le eq)
    rw [← prod,Nat.add_comm k a] at H
    apply room_mem.mpr
    refine ⟨pool_last hm (fun e => hd.mpr (h0 e)),Q.2-P.2,?_,?_⟩
    · simp only [generator,lt_self_iff_false,if_false]
      rw [hx,hy]
      convert H using 1
      ring
    · simp [generator,Int.ModEq]
  · exact fun _ _ _ _ h => congrArg Prod.snd h

lemma count_mid (hp : p.Prime) (hj : j < a) {u v : ℤ} {l : ℕ}
    (hl : 0 < l) (hk : l < k)
    (hy : Q.2-P.2 = z p j*u) (hu : ¬ (p:ℤ) ∣ u)
    (hx : Q.1-P.1 = z p l*(z p j*v)) (hv : ¬ (p:ℤ) ∣ v) :
    p^j ≤ (room p a k P Q).card := by
  obtain ⟨W,hw,he⟩ := many_roots (y:=u) hp hj hv
  rw [← hw]
  apply card_le_card_of_injOn (fun t : ℤ => (l,t))
  · intro t ht
    obtain ⟨hm,eq,hd⟩ := he t ht
    apply room_mem.mpr
    refine ⟨mem_union_left _ (mem_product.mpr ⟨mem_Icc.mpr ⟨hl,hk.le⟩,
        mem_units.mpr ⟨hm,mt hd.mp hu⟩⟩),z p j*v,?_,?_⟩
    · simp [generator,hk,hx,Int.ModEq]
    · simp only [generator,hk,if_true]
      rw [hy]
      convert scale_eq hj.le eq using 1
      ring
  · exact fun _ _ _ _ h => congrArg Prod.snd h

lemma room_lower (hp : p.Prime) (hj : j < a)
    (hy : z p j ∣ Q.2-P.2) (hu : ¬ z p (j+1) ∣ Q.2-P.2)
    (hx : z p (j+1) ∣ Q.1-P.1) : p^j ≤ (room p a k P Q).card := by
  obtain ⟨u,ey,he⟩ := exact_factor hy hu
  obtain ⟨v,hv⟩ := dvd_trans (z_dvd p (Nat.le_succ j)) hx
  rw [hv] at hx
  have hv' := scale_order hp hx
  by_cases hk : z p k ∣ v
  · obtain ⟨w,ew⟩ := hk
    refine count_last hp hj ey he (v:=w) ?_ ?_
    · rw [hv,ew]; ring
    · intro ek
      rw [ew,ek] at hv'
      simpa [z] using hv'
  · obtain ⟨l,hl,h1,h2⟩ := split_order hk
    have lpos : 0 < l := by
      by_contra! h'
      rw [show l = 0 by omega] at h2
      exact h2 (by simpa [z] using hv')
    obtain ⟨w,ew,h'⟩ := exact_factor h1 h2
    exact count_mid hp hj lpos hl ey he (by rw [hv,ew];ring) h'

end TorusPower
