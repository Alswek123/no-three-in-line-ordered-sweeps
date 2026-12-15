import StripeCap
import SmallSides
namespace Rectangle
open Finset Board Board.Grid Prellberg
noncomputable section

def exceptional (q p r : ℕ) (e : ℤ) (S : Finset Pt) : Finset Pt :=
  (blocks p S).filter (fun b => q+extra r b.1=5 ∧ q+extra r b.2=5 ∧
    shade e b=1 ∧ (fibre p S b).card=8)

def simple (S : Finset Pt) (L : Pt → ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, L a=L b → a=b

structure Queens (S : Finset Pt) : Prop where
  x : simple S Prod.fst
  y : simple S Prod.snd
  add : simple S plus
  sub : simple S minus

variable {q p r : ℕ} {e : ℤ} {S : Finset Pt}

private lemma isolated (h : Setup q p r e S) {L : Pt → ℤ} (k : bounded S L)
    (T : Finset ℤ) (ht : T.card ≤ 5)
    (s : ∀ w : Pt, 0 ≤ w.1 → w.1 < 5 → 0 ≤ w.2 → w.2 < 5 →
      (w.1+w.2)%2=1 → L w ∈ T)
    (aff : ∀ a, ∀ w ∈ fibre p S a, L w=(p:ℤ)*L (quo p w)+L a) :
    simple (exceptional q p r e S) L := by
  intro a ha b hb eq
  by_contra ab
  have high : (∑ u ∈ ({a,b}:Finset Pt), wt p S u) ≤ 2*(T.card:ℝ) := by
    apply family_levels k _ T (L a)
    intro u hu w hw
    simp only [mem_insert,mem_singleton] at hu
    have t : u ∈ exceptional q p r e S := hu.elim (fun c => c.symm ▸ ha) (fun c => c.symm ▸ hb)
    have lm : L u=L a := by rcases hu with rfl|rfl; rfl; exact eq.symm
    obtain ⟨_,i,j,f,_⟩ := mem_filter.mp t
    have w' := h.local_mem hw
    rw [i,j,f] at w'
    refine ⟨L (quo p w),s _ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2.1 w'.2.2.2.2,?_⟩
    rw [aff u w hw,lm]
  rw [sum_insert (by simpa using ab : a ∉ ({b}:Finset Pt)),sum_singleton] at high
  unfold wt at high
  rw [(mem_filter.mp ha).2.2.2.2,(mem_filter.mp hb).2.2.2.2] at high
  have l : (T.card:ℝ) ≤ 5 := by exact_mod_cast ht
  norm_num at high
  linarith only [high,l]

lemma Setup.queens (h : Setup q p r e S) : Queens (exceptional q p r e S) := by
  constructor
  · apply isolated h h.cap.1 (Ico 0 5) (by decide +kernel)
    · exact fun _ a b _ _ _ => mem_Ico.mpr ⟨a,b⟩
    exact fun _ _ hw => (retrieve hw).1
  · apply isolated h h.cap.2.1 (Ico 0 5) (by decide +kernel)
    · exact fun _ _ _ a b _ => mem_Ico.mpr ⟨a,b⟩
    exact fun _ _ hw => (retrieve hw).2
  · apply isolated h h.cap.2.2.1 {1,3,5,7} (by decide +kernel)
    · intro w a b c d e
      simp only [mem_insert,mem_singleton,plus]
      omega
    intro a w hw
    unfold plus
    rw [(retrieve hw).1,(retrieve hw).2]
    ring
  · apply isolated h h.cap.2.2.2 {-3,-1,1,3} (by decide +kernel)
    · intro w a b c d e
      simp only [mem_insert,mem_singleton,minus]
      omega
    intro a w hw
    unfold minus
    rw [(retrieve hw).1,(retrieve hw).2]
    ring

def shift (t : ℤ) (a : Pt) : Pt := (a.1-t,a.2-t)

lemma shift_card (t : ℤ) (S : Finset Pt) : (S.image (shift t)).card = S.card :=
  card_image_of_injective _ (by
    intro a b eq
    simp only [shift,Prod.mk.injEq] at eq
    exact Prod.ext (by omega) (by omega))

lemma simple.shifted {L : Pt → ℤ} (h : simple S L) (t : ℤ)
    (k : ∀ a b, L (shift t a)=L (shift t b) → L a=L b) :
    simple (S.image (shift t)) L := by
  intro a ha b hb eq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  rw [h u hu v hv (k u v eq)]

lemma Queens.shifted (h : Queens S) (t : ℤ) : Queens (S.image (shift t)) := by
  refine ⟨h.x.shifted t ?_,h.y.shifted t ?_,h.add.shifted t ?_,h.sub.shifted t ?_⟩ <;>
    intro a b k <;> simp only [plus,minus,shift] at k ⊢ <;> omega

lemma Queens.twice {n : ℕ} (h : Queens S) (he : e=0 ∨ e=1)
    (sub : S ⊆ cells n e) : 2*(S.card:ℝ) ∈ values n e := by
  rw [← values_eq n he]
  let w := fun p => if p ∈ S then (2:ℝ) else 0
  have rest (g : Pt → ℝ) : (∑ p ∈ cells n e, g p * w p) = ∑ p ∈ S, g p * 2 := by
    rw [← Finset.sum_subset sub (by intro x _ hx; simp [w,hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [w,hx]
  have lim (u : Pt → ℤ) (k : simple S u) (l : ℤ) :
      (∑ p ∈ cells n e, if u p = l then w p else 0) ≤ 2 := by
    have r := rest (fun x => if u x = l then 1 else 0)
    have t : (S.filter fun x => u x=l).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨a1,a2⟩ := mem_filter.mp ha
      obtain ⟨b1,b2⟩ := mem_filter.mp hb
      exact k a a1 b b1 (a2.trans b2.symm)
    rw [← sum_mul,sum_boole] at r
    simp only [ite_mul,one_mul,zero_mul] at r
    rw [r]
    linarith only [show ((S.filter fun x => u x=l).card:ℝ) ≤ 1 by exact_mod_cast t]
  refine ⟨w,⟨fun x _ => by unfold w; split <;> norm_num,lim Prod.fst h.x,lim Prod.snd h.y,
    lim plus h.add,lim minus h.sub⟩,?_⟩
  simpa [mul_comm] using rest (fun _ => 1)

lemma Queens.bound {n : ℕ} (o : Root) (h : Queens S) (he : e=0 ∨ e=1)
    (sub : S ⊆ cells n e) :
    (S.card:ℝ) ≤ 0.79*((n:ℝ)+1) := by
  have a := (maximum n e).2 (h.twice he sub)
  obtain ⟨w,hw,d⟩ := (maximum n e).1
  obtain ⟨t,vt,co⟩ := upper_bill o n e
  have l := (weak_dual vt hw).trans co
  rw [d] at l
  have m := mul_le_mul_of_nonneg_left (show alpha o ≤ 1.58 by linarith [(alpha_range o).2])
    (show 0 ≤ (n:ℝ)+1 by positivity)
  linarith only [l,m,a]

#print axioms Setup.queens
#print axioms Queens.bound
end
end Rectangle
