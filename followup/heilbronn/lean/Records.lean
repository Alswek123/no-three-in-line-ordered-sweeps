import Plan
namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {V : Type} [DecidableEq V]

namespace Plan
variable {d : Plan V} {s z : Book V} {i : V} {b : Bool}

lemma skip_weight (hi : d.first s i) (b : Bool) (v : V) (h : v ∈ insert i s.used)
    (O : Finset V) : (d.step s i b).weight d.m v O = s.weight d.m v O := by
  have hn : ¬d.targets s i v := by
    intro g
    exact (mem_insert.mp h).elim g.2.1 g.1
  rw [step,Book.put_weight hi.1]
  simp [Book.fac,hn]

structure Prefix (s z : Book V) : Prop where
  subs : s.used ⊆ z.used
  pay : ∀ j ∈ s.used, z.pay j = s.pay j
  hit : ∀ j ∈ s.used, z.hit j = s.hit j
  aim : ∀ j ∈ s.used, z.aim j = s.aim j

lemma Prefix.more (h : Prefix z s) (hi : d.first s i) (b : Bool) : Prefix z (d.step s i b) := by
  have ne (j : V) (hj : j ∈ z.used) : j ≠ i := by
    rintro rfl
    exact hi.1 (h.subs hj)
  exact ⟨fun _ hj => mem_insert_of_mem (h.subs hj),
    fun j hj => (Function.update_of_ne (ne j hj) _ _).trans (h.pay j hj),
    fun j hj => (Function.update_of_ne (ne j hj) _ _).trans (h.hit j hj),
    fun j hj => (Function.update_of_ne (ne j hj) _ _).trans (h.aim j hj)⟩

lemma Reach.origin (hz : d.Reach z) (j : V) (hj : j ∈ z.used) :
    ∃ s, d.Reach s ∧ d.first s j ∧ Prefix s z ∧
    z.pay j = d.prob s j ∧ z.aim j = d.targets s j ∧
    (z.hit j → 0 < z.pay j) ∧ ∀ O, z.weight d.m j O = s.weight d.m j O := by
  induction hz with
  | start => simp [zeroBook] at hj
  | @more s i b h hi hp ih =>
    have w := skip_weight hi b j hj
    rcases mem_insert.mp hj with rfl|hg
    · have pre : Prefix s s := ⟨Subset.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      refine ⟨s,h,hi,pre.more hi b,?_,?_,?_,w⟩ <;> simp [step,Book.put]
      exact hp
    · obtain ⟨u,g,f,pre,p,a,m,e⟩ := ih hg
      have ne : j ≠ i := by rintro rfl; exact hi.1 hg
      refine ⟨u,g,f,pre.more hi b,?_,?_,?_,fun O => (w O).trans (e O)⟩ <;>
        simp only [step,Book.put,Function.update_of_ne ne] <;> assumption

lemma Reach.bounds (hz : d.Reach z) (j : V) (hj : j ∈ z.used) :
    0 ≤ z.pay j ∧ z.pay j ≤ d.β ∧ z.pay j ≤ z.q d.m j := by
  obtain ⟨s,_,_,_,p,_,_,w⟩ := hz.origin _ hj
  rw [p, Book.q,w]
  exact d.prices _ _

lemma Reach.fees (hz : d.Reach z) (j : V) (hj : j ∈ z.used) :
    0 ≤ fee (z.pay j) ∧ fee (z.pay j) ≤ 11/10*z.pay j := by
  have h := hz.bounds j hj
  have b := fee_bounds h.1 (h.2.1.trans d.small)
  exact ⟨h.1.trans b.1,b.2⟩

lemma Reach.prior (hz : d.Reach z) (j : V) (hj : j ∈ z.used) :
    ∀ k ∉ z.used, d.rank j < d.rank k := by
  induction hz with
  | start => simp [zeroBook] at hj
  | @more s i b h hi hp ih =>
    intro k hk
    have t : k ≠ i ∧ k ∉ s.used := by simpa [step,Book.put] using hk
    rcases mem_insert.mp hj with rfl|hg
    · exact lt_of_le_of_ne (hi.2 _ t.2) (fun eq => t.1 (d.inj eq.symm))
    · exact ih hg _ t.2

lemma Reach.no_unseen (hz : d.Reach z) (j : V) (hj : j ∉ z.used) : z.hit j = false := by
  induction hz with
  | start => rfl
  | @more s i b h hi hp ih =>
    have t : j ≠ i ∧ j ∉ s.used := by simpa [step,Book.put] using hj
    simp [step,Book.put,Function.update_of_ne t.1,ih t.2]

lemma Reach.qcap (hz : d.Reach z) (v : V) : z.q d.m v ≤ 2*d.β := by
  induction hz with
  | start => simp [Book.q,Book.weight,zeroBook]; linarith [d.start,d.pos]
  | @more s i b h hi hp ih =>
    rw [Book.q,step,Book.put_weight hi.1]
    change s.q d.m v * _ ≤ _
    unfold Book.fac
    split
    · rename_i ht
      have q := ht.1.2.2.1
      have f := (d.prices s i).2.1.trans d.small
      split
      · rw [mul_zero]; linarith [d.start,d.pos]
      · rw [exp_fee (by linarith : d.prob s i < 1), ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        nlinarith [d.start,d.pos]
    · simpa using ih

end Plan

end
end Heil
