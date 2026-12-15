import AxisCharge
/-! Reduction of the physical board to its occupied residue pairs.
No primality or arc hypothesis. -/
namespace Rectangle
open Finset Prellberg
noncomputable section

def red (p : ℕ) (w : Pt) : Pt := (w.1%p,w.2%p)
def quo (p : ℕ) (w : Pt) : Pt := (w.1/p,w.2/p)
def blocks (p : ℕ) (S : Finset Pt) : Finset Pt := S.image (red p)
def fibre (p : ℕ) (S : Finset Pt) (b : Pt) := S.filter fun w => red p w=b
def localSet (p : ℕ) (S : Finset Pt) (b : Pt) := (fibre p S b).image (quo p)
def wt (p : ℕ) (S : Finset Pt) (b : Pt) : ℝ := (fibre p S b).card
def shade (e : ℤ) (b : Pt) : ℤ := (e-b.1-b.2)%2

def inside (u v : ℕ) (e : ℤ) (s : Finset Pt) : Prop :=
  ∀ w ∈ s, 0 ≤ w.1 ∧ w.1 < u ∧ 0 ≤ w.2 ∧ w.2 < v ∧ (w.1+w.2)%2=e

structure Setup (q p r : ℕ) (e : ℤ) (S : Finset Pt) : Prop where
  odd : (p:ℤ)%2=1
  small : r<p
  sub : S ⊆ cells (q*p+r) e
  cap : lines S

variable {q p r : ℕ} {e : ℤ} {S : Finset Pt} {b w : Pt}

lemma Setup.pos (h : Setup q p r e S) : (0:ℤ)<p := by
  have := h.small
  omega

lemma Setup.block_mem (h : Setup q p r e S) (u : b ∈ blocks p S) :
    b.1 ∈ Ico (0:ℤ) p ∧ b.2 ∈ Ico (0:ℤ) p := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp u
  simp only [red,mem_Ico]
  exact ⟨⟨Int.emod_nonneg _ h.pos.ne',Int.emod_lt_of_pos _ h.pos⟩,
    ⟨Int.emod_nonneg _ h.pos.ne',Int.emod_lt_of_pos _ h.pos⟩⟩

lemma retrieve (hw : w ∈ fibre p S b) :
    w.1 = (p:ℤ)*(quo p w).1+b.1 ∧ w.2 = (p:ℤ)*(quo p w).2+b.2 := by
  rw [← (mem_filter.mp hw).2]
  exact ⟨(Int.ediv_add_emod _ _).symm,(Int.ediv_add_emod _ _).symm⟩

lemma quo_inj (p : ℕ) (S : Finset Pt) (b : Pt) :
    Set.InjOn (quo p) (fibre p S b) := by
  intro v hv w hw eq
  obtain ⟨a,c⟩ := retrieve hv
  rw [eq] at a c
  exact Prod.ext (a.trans (retrieve hw).1.symm) (c.trans (retrieve hw).2.symm)

lemma local_card (p : ℕ) (S : Finset Pt) (b : Pt) :
    (localSet p S b).card = (fibre p S b).card := card_image_of_injOn (quo_inj _ _ _)

lemma total_wt (p : ℕ) (S : Finset Pt) :
    (∑ b ∈ blocks p S, wt p S b) = (S.card:ℝ) := by
  have h : S.card = ∑ b ∈ blocks p S, (fibre p S b).card :=
    card_eq_sum_card_fiberwise (f:=red p) (fun _ hw => mem_image_of_mem _ hw)
  unfold wt
  exact_mod_cast h.symm

lemma Setup.axis (h : Setup q p r e S) {x : ℤ} (a : 0 ≤ x)
    (c : x < ((q*p+r:ℕ):ℤ)) : 0 ≤ x/p ∧ x/p < ((q+extra r (x%p):ℕ):ℤ) := by
  have j := Int.ediv_add_emod x p
  have k := Int.emod_nonneg x h.pos.ne'
  have s := h.small
  push_cast at c
  refine ⟨Int.ediv_nonneg a h.pos.le,?_⟩
  by_contra! l
  have m := mul_le_mul_of_nonneg_left l h.pos.le
  unfold extra at m
  split at m <;> push_cast at m <;> linarith

lemma Setup.local_mem (h : Setup q p r e S) (hw : w ∈ fibre p S b) :
    0 ≤ (quo p w).1 ∧ (quo p w).1 < ((q+extra r b.1:ℕ):ℤ) ∧
    0 ≤ (quo p w).2 ∧ (quo p w).2 < ((q+extra r b.2:ℕ):ℤ) ∧
    ((quo p w).1+(quo p w).2)%2 = shade e b := by
  obtain ⟨hs,eq⟩ := mem_filter.mp hw
  have a := h.sub hs
  simp only [cells,mem_filter,mem_product,mem_Ico] at a
  obtain ⟨⟨⟨u,v⟩,⟨j,k⟩⟩,l⟩ := a
  have i := h.axis u v
  have t := h.axis j k
  change (w.1%p,w.2%p) = b at eq
  have i' : w.1%p=b.1 := congrArg Prod.fst eq
  have t' : w.2%p=b.2 := congrArg Prod.snd eq
  rw [i'] at i
  rw [t'] at t
  refine ⟨i.1,i.2,t.1,t.2,?_⟩
  obtain ⟨f,g⟩ := retrieve hw
  have d (y : ℤ) : (p:ℤ)*y%2 = y%2 := by
    rw [Int.mul_emod,h.odd,one_mul,Int.emod_emod]
  have d1 := d (quo p w).1
  have d2 := d (quo p w).2
  unfold shade
  omega

lemma Setup.fit (h : Setup q p r e S) (b : Pt) :
    inside (q+extra r b.1) (q+extra r b.2) (shade e b) (localSet p S b) := by
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  exact h.local_mem hw

lemma transfer {T : Finset Pt} {x y : Pt → ℤ} {f : Pt → Pt}
    (sub : T ⊆ S) (k : bounded S x)
    (h : ∀ a ∈ T, ∀ b ∈ T, y (f a) = y (f b) → x a=x b) :
    bounded (T.image f) y := by
  intro j
  let V := (T.image f).filter (fun u => y u=j)
  rcases V.eq_empty_or_nonempty with hz|⟨u,hu⟩
  · change V.card ≤ 2
    simp [hz]
  obtain ⟨hu,r⟩ := mem_filter.mp hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  refine le_trans (card_le_card (t:=(S.filter (fun b => x b=x a)).image f) ?_)
    (card_image_le.trans (k _))
  intro v hv
  obtain ⟨hv,s⟩ := mem_filter.mp hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨b,mem_filter.mpr ⟨sub hb,h b hb a ha (s.trans r.symm)⟩,rfl⟩

lemma inherited (p : ℕ) (b : Pt) (k : lines S) : lines (localSet p S b) := by
  have sub : fibre p S b ⊆ S := filter_subset _ _
  refine ⟨transfer sub k.1 ?_,transfer sub k.2.1 ?_,
    transfer sub k.2.2.1 ?_, transfer sub k.2.2.2 ?_⟩
  · intro a ha c hc eq
    rw [(retrieve ha).1,(retrieve hc).1,eq]
  · intro a ha c hc eq
    rw [(retrieve ha).2,(retrieve hc).2,eq]
  · intro a ha c hc eq
    unfold plus at *
    rw [(retrieve ha).1,(retrieve ha).2,(retrieve hc).1,(retrieve hc).2]
    linear_combination (p:ℤ)*eq
  · intro a ha c hc eq
    unfold minus at *
    rw [(retrieve ha).1,(retrieve ha).2,(retrieve hc).1,(retrieve hc).2]
    linear_combination (p:ℤ)*eq

end
end Rectangle
