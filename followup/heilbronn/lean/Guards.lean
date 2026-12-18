import Records
namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {V : Type} [DecidableEq V]

namespace Plan
variable {d : Plan V} {s z : Book V} {i : V} {b : Bool}

lemma Prefix.total_le (h : Prefix s z) (hz : d.Reach z) (L : Finset V) :
    s.total L ≤ z.total L := by
  unfold Book.total
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun j => if j ∈ L then fee (z.pay j) else 0)
    h.subs (fun j hj _ => by dsimp only; split; exact (hz.fees j hj).1; exact le_rfl))
  exact (sum_congr rfl fun j hj => by dsimp only; rw [h.pay j hj]).le

lemma Prefix.cross_le (h : Prefix s z) (hz : d.Reach z) (v w : V) :
    s.cross d v w ≤ z.cross d v w := by
  unfold Book.cross
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f:=fun j => if d.off v w j ∧ z.aim j v ∧ z.aim j w then fee (z.pay j) else 0)
    h.subs (fun j hj _ => by dsimp only; split; exact (hz.fees j hj).1; exact le_rfl))
  exact (sum_congr rfl fun j hj => by dsimp only; rw [h.pay j hj,h.aim j hj]).le

lemma Reach.shortfall (hz : d.Reach z) (j : V) (hj : j ∈ z.used)
    (hp : z.pay j < z.q d.m j) : d.closed z j := by
  obtain ⟨s,_,_,h,p,_,_,w⟩ := hz.origin _ hj
  have c : d.closed s j := by
    by_contra hn
    rw [p,prob,if_neg hn,Book.q,Book.q,w] at hp
    exact lt_irrefl _ hp
  rcases c with q|⟨r,hr,y,k⟩|⟨L,hl,hm,e⟩|⟨v,u,n,e⟩
  · left
    rw [Book.q,w]
    exact q
  · exact Or.inr (Or.inl ⟨r,h.subs hr,(h.hit _ hr).trans y,k⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨L,hl,hm,e.trans_le (h.total_le hz L)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v,u,n,e.trans_le (h.cross_le hz v u)⟩))

omit [DecidableEq V] in
lemma delta_nonneg (d : Plan V) : 0 ≤ d.δ := by linarith [d.pos,d.start,d.fine]

lemma increment {c : Prop} [Decidable c] {a r : ℝ}
    (h : a ≤ r + d.δ) (live : c → 0 < d.prob s i → a ≤ r) :
    a + (if c then fee (d.prob s i) else 0) ≤ r + d.δ := by
  split
  · rename_i hc
    have t := d.prices s i
    rcases t.1.eq_or_lt with e|e
    · rw [← e,fee_zero,add_zero]; exact h
    · exact add_le_add (live hc e) (by
        linarith [(fee_bounds t.1 (t.2.1.trans d.small)).2,t.2.1,d.fine,d.pos,d.start])
  · simpa using h

lemma live (hp : 0 < d.prob s i) : ¬d.closed s i := by
  intro g
  simp [prob,g] at hp

lemma Reach.track (hz : d.Reach z) {L : Finset V} (hL : L ∈ d.tracks) :
    z.total L ≤ d.cap L + d.δ := by
  induction hz with
  | start => simpa [Book.total,zeroBook] using add_nonneg (d.good L) d.delta_nonneg
  | @more s i b h hi hp ih =>
    rw [step,Book.put_total hi.1]
    exact increment ih fun h₁ h₂ => le_of_not_gt fun g =>
      live h₂ (Or.inr (Or.inr (Or.inl ⟨L,hL,h₁,g⟩)))

lemma Reach.global (hz : d.Reach z) {v w : V} (hv : v ≠ w) :
    z.cross d v w ≤ d.δ + d.δ := by
  induction hz with
  | start => simpa [Book.cross,zeroBook] using add_nonneg d.delta_nonneg d.delta_nonneg
  | @more s i b h hi hp ih =>
    rw [step,Book.put_cross hi.1]
    exact increment ih fun _ h₂ => le_of_not_gt fun g =>
      live h₂ (Or.inr (Or.inr (Or.inr ⟨v,w,hv,g⟩)))

lemma Reach.killed (_hz : d.Reach z) {v : V} (hi : i ∈ z.used) (hx : z.hit i)
    (ha : z.aim i v) : z.q d.m v = 0 := by
  rw [Book.q,Book.weight,prod_eq_zero hi, mul_zero]
  simp [Book.A,ha,hx]


lemma Reach.frozen (hz : d.Reach z) (v : V) (hv : z.q d.m v ≤ d.β)
    (j : V) (hj : j ∈ z.used) :
    ∃ s, d.Reach s ∧ d.first s j ∧ Prefix s z ∧ z.aim j = d.targets s j ∧
    s.q d.m v ≤ d.β := by
  induction hz with
  | start => simp [zeroBook] at hj
  | @more s i b h hi hp ih =>
    have small : s.q d.m v ≤ d.β := by
      by_contra! g
      have hn : ¬ d.targets s i v := fun x => not_le.mpr g x.2.2.1
      rw [Book.q,step,Book.put_weight hi.1] at hv
      simp [Book.fac,hn] at hv
      exact not_le.mpr g hv
    rcases mem_insert.mp hj with rfl|h₁
    · have pre : Prefix s s := ⟨Subset.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      exact ⟨s,h,hi,pre.more hi b,by simp [step,Book.put],small⟩
    · obtain ⟨u,g,f,pre,e,q⟩ := ih small h₁
      have ne : j ≠ i := by rintro rfl; exact hi.1 h₁
      exact ⟨u,g,f,pre.more hi b,by simp [step,Book.put,Function.update_of_ne ne,e],q⟩

lemma Reach.picked (hz : d.Reach z) {v : V} (hv : z.hit v) :
    v ∈ z.used ∧ 0 < z.q d.m v ∧ z.q d.m v ≤ d.β := by
  have h : v ∈ z.used := by
    by_contra ne
    simp [hz.no_unseen v ne] at hv
  obtain ⟨s,_,_,_,p,_,g,w⟩ := hz.origin v h
  have y := g hv
  rw [p] at y
  refine ⟨h,?_⟩
  rw [Book.q,w]
  have t := (d.prices s v).2.1
  have ok := live y
  rw [prob,if_neg ok] at y t
  exact ⟨y,t⟩

end Plan

end
end Heil
