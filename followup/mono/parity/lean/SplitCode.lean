import SplitCover

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! A finite family of triples with a distinguished rational label.
The auxiliary word records two shorter integers and a finite choice of
orientation. A list may vary with the word and with the chosen anchor. -/

abbrev Board := Finset Site
abbrev Catalog := Finset Board
abbrev Menu := Site → Tail → ListOfStrips

structure Encoding (n B L : ℕ) where
  grid : Board
  triples : Catalog
  grid_card : grid.card ≤ n*n
  shape : ∀ T ∈ triples, T ⊆ grid ∧ T.card = 3
  fr : Board → Fr
  aux : Site → Board → Tail
  height : ∀ T ∈ triples, B ≤ (fr T).2 ∧ (fr T).2 < 2^L
  reduced : ∀ T ∈ triples, (fr T).1 ≤ (fr T).2 ∧ Nat.Coprime (fr T).1 (fr T).2
  words_mem : ∀ T ∈ triples, ∀ x ∈ T, ∀ H, 0 < H → H ≤ (fr T).2 → aux x T ∈ words n H
  recovers : ∀ x T U, T ∈ triples → U ∈ triples → x ∈ T → x ∈ U →
    aux x T = aux x U → fr T = fr U → T = U

def Light (K W : ℝ) (F : Menu) : Prop := ∀ x a, Small K W (F x a)

variable {n B L : ℕ} (E : Encoding n B L) {K W : ℝ}

def marked (F : Menu) (x : Site) : Catalog :=
  E.triples.filter (fun T => x ∈ T ∧ hit (F x (E.aux x T)) (value (E.fr T)))

def sectionAt (F : Menu) (x : Site) (H : ℕ) :=
  (marked E F x).filter (fun T => H ≤ (E.fr T).2 ∧ (E.fr T).2 < 2*H)

theorem at_height (F : Menu) (x : Site) (H : ℕ)
    (hp : 0 < H) (bp : 0 < B) (hk : 0 ≤ K) (hw : 0 ≤ W) (size : Light K W F) :
    ((sectionAt E F x H).card:ℝ) ≤ 192*(n:ℝ)^2*(K/B^2+W) := by
  by_cases h : B ≤ 2*H
  · let S := sectionAt E F x H
    let f := fun a => S.filter (fun T => E.aux x T = a)
    have sub : ∀ T ∈ S, ∃ a ∈ words n H, T ∈ f a := by
      intro T ht
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
      obtain ⟨et,xt,_⟩ := mem_filter.mp h₁
      exact ⟨_,E.words_mem T et x xt H hp h₂.1,mem_filter.mpr ⟨ht,rfl⟩⟩
    have cost : ∀ a ∈ words n H, ((f a).card:ℝ) ≤ K+4*(H:ℝ)^2*W := by
      intro a _
      apply list_card (H:=H) E.fr _ _ (size x a)
      · intro T ht
        obtain ⟨st,eq⟩ := mem_filter.mp ht
        obtain ⟨mt,_⟩ := mem_filter.mp st
        rw [← eq]
        exact (mem_filter.mp mt).2.2
      · intro T ht
        obtain ⟨mt,le,lt⟩ := mem_filter.mp (mem_filter.mp ht).1
        exact ⟨hp.trans_le le,le,lt,E.reduced T (mem_filter.mp mt).1⟩
      · intro T ht U hu he
        obtain ⟨st,eq⟩ := mem_filter.mp ht
        obtain ⟨su,eq'⟩ := mem_filter.mp hu
        obtain ⟨et,xt,_⟩ := mem_filter.mp (mem_filter.mp st).1
        obtain ⟨eu,xu,_⟩ := mem_filter.mp (mem_filter.mp su).1
        exact E.recovers x T U et eu xt xu (eq.trans eq'.symm) he
    exact (mul_cover f sub cost).trans (lift_cost h bp hk hw)
  · have e : sectionAt E F x H = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro T ht
      obtain ⟨mt,_,lt⟩ := mem_filter.mp ht
      exact h ((E.height T (mem_filter.mp mt).1).1.trans lt.le)
    rw [e,card_empty,Nat.cast_zero]
    positivity

theorem to_band {j : ℕ} (p : 0 < j) (h : j < 2^L) :
    ∃ i ∈ range L, 2^i ≤ j ∧ j < 2*2^i := by
  have e := Nat.pow_log_le_self 2 p.ne'
  have lt : Nat.log 2 j < L := by
    by_contra! g
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) g).trans e)) h
  refine ⟨_,mem_range.mpr lt,e,?_⟩
  rw [mul_comm, ← pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) j

def cap (n B L : ℕ) (K W : ℝ) := 192*(n:ℝ)^2*L*(K/B^2+W)

theorem at_point (F : Menu) (x : Site) (bp : 0 < B)
    (hk : 0 ≤ K) (hw : 0 ≤ W) (size : Light K W F) :
    ((marked E F x).card:ℝ) ≤ cap n B L K W := by
  have sub : ∀ T ∈ marked E F x, ∃ i ∈ range L, T ∈ sectionAt E F x (2^i) := by
    intro T ht
    obtain ⟨l,h⟩ := E.height T (mem_filter.mp ht).1
    obtain ⟨i,hi,e⟩ := to_band (bp.trans_le l) h
    exact ⟨i,hi,mem_filter.mpr ⟨ht,e⟩⟩
  have z := mul_cover (fun i => sectionAt E F x (2^i)) sub
    (fun i _ => at_height E F x (2^i) (by positivity) bp hk hw size)
  rw [card_range] at z
  exact z.trans_eq (by unfold cap; ring)

end Layers
end Reveal
