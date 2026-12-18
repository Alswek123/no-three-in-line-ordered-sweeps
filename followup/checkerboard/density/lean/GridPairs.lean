import GridEnergy

namespace GridDensity
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000


def determinant (a b c : Site) : ℤ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def Legal (s : Finset Site) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → y ≠ z → x ≠ z →
    determinant x y z ≠ 0

lemma no_chain {s : Finset Site} (L : Legal s) (x h : Site) (hn : h ≠ 0)
    (h1 : x ∈ s) (h2 : x+h ∈ s) (h3 : x+h+h ∈ s) : False := by
  have e1 : x ≠ x+h := fun e => hn (add_left_cancel ((e.symm).trans (add_zero x).symm))
  have e2 : x+h ≠ x+h+h := fun e => hn (add_left_cancel ((e.symm).trans (add_zero (x+h)).symm))
  have e3 : x ≠ x+h+h := by
    intro h4
    have ha := congrArg Prod.fst h4
    have hb := congrArg Prod.snd h4
    simp only [Prod.fst_add,Prod.snd_add] at ha hb
    apply hn
    apply Prod.ext <;> simp <;> omega
  apply L x h1 (x+h) h2 (x+h+h) h3 e1 e2 e3
  simp only [determinant,Prod.fst_add,Prod.snd_add]
  ring

lemma matching {s : Finset Site} (L : Legal s) (h : Site) (hn : h ≠ 0) :
    Disjoint (starts s h) (moved (starts s h) h) := by
  rw [Finset.disjoint_left]
  intro y hy hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact no_chain L x h hn (mem_filter.mp hx).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2

lemma endpoints {s : Finset Site} (L : Legal s) (h : Site) (hn : h ≠ 0) :
    starts s h ∪ moved (starts s h) h ⊆ s ∧
    (starts s h ∪ moved (starts s h) h).card = 2 * mult s h := by
  constructor
  · intro y hy
    rcases mem_union.mp hy with hy|hy
    · exact (mem_filter.mp hy).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
  · rw [card_union_of_disjoint (matching L h hn),moved_card,mult,two_mul]

def Box (t : Finset Site) (D : ℤ) : Prop :=
  ∀ z ∈ t, 0 ≤ z.1 ∧ z.1 ≤ D ∧ 0 ≤ z.2 ∧ z.2 ≤ D

theorem twenty_five (b s t : Finset Site) (cov : Covers b s t)
    (L : Legal s) (D : ℤ) (bound : Box t D)
    (ht : 0 < t.card) (hs : 17*s.card ≤ 2*t.card) (f : Site → ℚ)
    (h : 241186*(t.card:ℚ)^2 ≤ 10000 * ∑ z ∈ b, (2*f z*(hits s t z:ℚ) - f z ^ 2)) :
    ∃ d : Site, d ≠ 0 ∧ |d.1| ≤ D ∧ |d.2| ≤ D ∧
      25 ≤ (starts s d).card ∧ Disjoint (starts s d) (moved (starts s d) d) ∧
      starts s d ∪ moved (starts s d) d ⊆ s ∧
      50 ≤ (starts s d ∪ moved (starts s d) d).card := by
  obtain ⟨a,ha,z,hz,haz,w⟩ := large_score b s t cov ht hs f h
  have ne := sub_ne_zero.mpr haz
  obtain ⟨ha0,ha1,ha2,ha3⟩ := bound a ha
  obtain ⟨hz0,hz1,hz2,hz3⟩ := bound z hz
  obtain ⟨sub,cnt⟩ := endpoints L _ ne
  refine ⟨a-z,ne,?_,?_,w,matching L _ ne,sub,?_⟩
  · simp only [Prod.fst_sub,abs_le]; omega
  · simp only [Prod.snd_sub,abs_le]; omega
  · rw [cnt]; omega

end GridDensity
