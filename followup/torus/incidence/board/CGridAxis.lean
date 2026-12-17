import CSqAsymp
import Modulus
/-! Counting occupied residues by the number of actual first-coordinate levels. -/
namespace TorusCount
open TorusSix Finset Prellberg
noncomputable section
open scoped Classical
variable {p a q r L d h n m k : ℕ} {e : ℤ} {S : Board}

def support (m : ℕ) (S : Board) := S.image (residue m m)

lemma board_mem (sub : S ⊆ cells n e) {P : Pt} (h : P ∈ S) :
    0 ≤ P.1 ∧ P.1 < n ∧ 0 ≤ P.2 ∧ P.2 < n ∧ (P.1+P.2)%2=e := by
  obtain ⟨a,b⟩ := mem_filter.mp (sub h)
  obtain ⟨c,d⟩ := mem_product.mp a
  exact ⟨(mem_Ico.mp c).1,(mem_Ico.mp c).2,(mem_Ico.mp d).1,(mem_Ico.mp d).2,b⟩

lemma intact (sub : S ⊆ cells n e) (le : n ≤ m) : support m S = S := by
  have he : ∀ P ∈ S, residue m m P = P := by
    intro P h
    obtain ⟨a,b,c,d,_⟩ := board_mem sub h
    have ineq : (n:ℤ) ≤ m := by exact_mod_cast le
    exact Prod.ext (Int.emod_eq_of_lt a (b.trans_le ineq)) (Int.emod_eq_of_lt c (d.trans_le ineq))
  unfold support
  rw [show S.image (residue m m) = S.image id from image_congr he, image_id]

lemma mono_image (sub : S ⊆ cells n e) (m : ℕ) : Mono (support (2*m) S) e := by
  intro P h
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp h
  have hx := (board_mem sub hQ).2.2.2.2
  have hd : (2:ℤ) ∣ ↑(2*m:ℕ) := by simp
  simp only [residue]
  rw [← hx]
  exact ((TorusPower.zmod ((2*m:ℕ):ℤ) Q.1).of_dvd hd).add
    ((TorusPower.zmod ((2*m:ℕ):ℤ) Q.2).of_dvd hd)

def strip (m q : ℕ) (S : Board) : Finset ℤ :=
  (Ico (0:ℤ) q ×ˢ support m S).image (fun t => (m:ℤ)*t.1+t.2.1)

lemma strip_size (m q : ℕ) (S : Board) : (strip m q S).card ≤ q*(support m S).card := by
  have h := card_image_le (f:=fun t : ℤ × Pt => (m:ℤ)*t.1+t.2.1)
    (s:=Ico (0:ℤ) q ×ˢ support m S)
  simpa [strip,card_product] using h

lemma on_strip (hm : 0 < m) {P : Pt} (h : P ∈ S) (hp : 0 ≤ P.1) (b : P.1 < (m:ℤ)*q) :
    P.1 ∈ strip m q S := by
  have ht : (0:ℤ) < m := by exact_mod_cast hm
  refine mem_image.mpr ⟨(P.1/(m:ℤ),residue m m P),mem_product.mpr
    ⟨mem_Ico.mpr ⟨Int.ediv_nonneg hp ht.le,Int.ediv_lt_of_lt_mul ht ?_⟩,mem_image_of_mem _ h⟩,
      Int.ediv_add_emod _ _⟩
  rwa [mul_comm]

lemma levels (ok : Rectangle.lines S) (U : Finset ℤ) (h : ∀ P ∈ S, P.1 ∈ U) :
    S.card ≤ 2*U.card := by
  have hh : Set.MapsTo Prod.fst (S : Set Pt) ↑U := fun P hp => h P hp
  rw [card_eq_sum_card_fiberwise hh]
  exact le_trans (sum_le_card_nsmul _ _ 2 (fun i _ => ok.1 i)) (by simp [mul_comm])

lemma stripes (hm : 0 < m) (hr : r < m) (sub : S ⊆ cells (m*q+r) e)
    (ok : Rectangle.lines S) :
    S.card ≤ 2*(q*(support m S).card + r) ∧ S.card ≤ 2*((q+1)*(support m S).card) := by
  have ht : ∀ P ∈ S, 0 ≤ P.1 ∧ P.1 < (m:ℤ)*q+r := by
    intro P h
    have t := board_mem sub h
    exact ⟨t.1,by simpa only [Nat.cast_add,Nat.cast_mul] using t.2.1⟩
  constructor
  · let V := Ico ((m:ℤ)*q) ((m:ℤ)*q+r)
    have hv : V.card = r := by simp [V]
    have he := (card_union_le (strip m q S) V).trans
      (Nat.add_le_add (strip_size _ _ _) hv.le)
    refine le_trans (levels ok _ ?_) (Nat.mul_le_mul_left 2 he)
    intro P h
    by_cases u : P.1 < (m:ℤ)*q
    · exact mem_union_left _ (on_strip hm h (ht P h).1 u)
    · exact mem_union_right _ (mem_Ico.mpr ⟨le_of_not_gt u,(ht P h).2⟩)
  · refine le_trans (levels ok _ ?_) (Nat.mul_le_mul_left 2 (strip_size m (q+1) S))
    intro P h
    apply on_strip hm h (ht P h).1
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    have u := (ht P h).2
    omega


lemma even_floor (hm : 0 < m) (hmn : 2*m ≤ n)
    (sub : S ⊆ cells n e) (ok : Rectangle.lines S) (hs : 3*n ≤ 2*S.card) :
    9*m ≤ 8*(support (2*m) S).card := by
  let q := n/(2*m)
  let r := n%(2*m)
  have eq : 2*m*q + r = n := by rw [Nat.add_comm]; exact Nat.mod_add_div _ _
  have hq : 1 ≤ q := Nat.div_pos hmn (by omega)
  have hn : m ≤ m*q := by simpa using Nat.mul_le_mul_left m hq
  have b := stripes (show 0 < 2*m by omega)
    (show r < 2*m from Nat.mod_lt n (by omega)) (show S ⊆ cells (2*m*q+r) e by rwa [eq]) ok
  by_contra! hu
  have hb := Nat.mul_lt_mul_of_pos_left hu (by omega : 0 < q)
  nlinarith [b.1,b.2]

end
end TorusCount
