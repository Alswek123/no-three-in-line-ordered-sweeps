import SeedEdit

/-!
Transfer from a finite probability law on caps. All coordinates are actual
lattice sites. The input includes single-site and pair inclusion bounds.
-/
namespace Planting

open Fifths Finset

variable {ι α : Type} [DecidableEq α]

def mass (D : Finset ι) (w : ι → ℝ) (C : ι → Finset α) (x : α) : ℝ :=
  ∑ i ∈ D, if x ∈ C i then w i else 0

lemma mean_hits (D : Finset ι) (w : ι → ℝ) (C : ι → Finset α) (A : Finset α) :
    (∑ i ∈ D, w i * ((A ∩ C i).card:ℝ)) = ∑ x ∈ A, mass D w C x := by
  have e (i : ι) : ((A ∩ C i).card:ℝ) = ∑ x ∈ A, if x ∈ C i then (1:ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter]
  simp_rw [e,mul_sum,mul_ite,mul_one,mul_zero]
  exact sum_comm

variable {N j : ℕ} {T F : Finset Site}

def output (N : ℕ) (T F C : Finset Site) := T ∪ repair N T F C

theorem legal (t : T ⊆ board N) (c : Cap T) (d : Disjoint T F)
    {C : Finset Site} (b : C ⊆ board N) (a : Cap C) :
    T ⊆ output N T F C ∧ output N T F C ⊆ board N ∧
      Cap (output N T F C) ∧ Disjoint (output N T F C) F := by
  refine ⟨subset_union_left,union_subset t (fun _ h => b (repair_mem h).1),
    repair_cap t c b a, Finset.disjoint_left.mpr ?_⟩
  intro x h
  rcases mem_union.mp h with u|u
  · exact Finset.disjoint_left.mp d u
  · exact (repair_mem u).2.2.1

/-- A loss formula which also applies to highly nonuniform sample laws. -/
theorem transfer (t : T ⊆ board N) (tc : Cap T) (d : Disjoint T F)
    (D : Finset ι) (w : ι → ℝ) (C : ι → Finset Site)
    (nn : ∀ i ∈ D, 0 ≤ w i) (total : ∑ i ∈ D, w i = 1)
    (b : ∀ i ∈ D, C i ⊆ board N) (a : ∀ i ∈ D, Cap (C i)) :
    ∃ S : Finset Site, T ⊆ S ∧ S ⊆ board N ∧ Cap S ∧ Disjoint S F ∧
      (T.card:ℝ) + (∑ i ∈ D, w i * (C i).card) ≤ (S.card:ℝ) +
        (∑ x ∈ shadow N T ∪ F, mass D w C x) +
        ∑ e ∈ threats N T, mass D w (fun i => C i ×ˢ C i) e := by
  have neD : D.Nonempty := by
    by_contra no
    have e : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp no
    rw [e,sum_empty] at total
    exact zero_ne_one total
  obtain ⟨i,hi,maxi⟩ := exists_max_image D (fun i => (output N T F (C i)).card) neD
  let S := output N T F (C i)
  obtain ⟨tS,sB,cS,sD⟩ := legal t tc d (b i hi) (a i hi)
  refine ⟨S,tS,sB,cS,sD,?_⟩
  let A := shadow N T ∪ F
  let B := threats N T
  have h (k : ι) (hk : k ∈ D) : w k * ((T.card:ℝ) + (C k).card) ≤
      w k * ((S.card:ℝ) + (A ∩ C k).card + (B ∩ (C k ×ˢ C k)).card) := by
    apply mul_le_mul_of_nonneg_left _ (nn k hk)
    have r : T.card + (C k).card ≤ S.card +
        (A ∩ C k).card + (B ∩ (C k ×ˢ C k)).card :=
      (repair_size (C:=C k) (F:=F) t).trans
        (Nat.add_le_add_right (Nat.add_le_add_right (maxi k hk) _) _)
    exact_mod_cast r
  have g := sum_le_sum h
  simp_rw [mul_add,sum_add_distrib] at g
  rw [← sum_mul,total,one_mul,← sum_mul,total,one_mul] at g
  rw [← mean_hits,← mean_hits]
  exact g

/-- A finite extension estimate for any uniformly bounded inclusion probabilities. -/
theorem transfer_bound (u : N ≤ 2^j) (t : T ⊆ board N) (tc : Cap T) (d : Disjoint T F)
    (D : Finset ι) (w : ι → ℝ) (C : ι → Finset Site)
    (nn : ∀ i ∈ D, 0 ≤ w i) (total : ∑ i ∈ D, w i = 1)
    (b : ∀ i ∈ D, C i ⊆ board N) (a : ∀ i ∈ D, Cap (C i))
    {p q : ℝ} (pp : 0 ≤ p) (pq : 0 ≤ q)
    (one : ∀ x, mass D w C x ≤ p)
    (two : ∀ x ∈ board N, ∀ y ∈ board N, y ≠ x →
      mass D w (fun i => C i ×ˢ C i) (x,y) ≤ q) :
    ∃ S : Finset Site, T ⊆ S ∧ S ⊆ board N ∧ Cap S ∧ Disjoint S F ∧
      (T.card:ℝ) + (∑ i ∈ D, w i * (C i).card) ≤ (S.card:ℝ) +
        ((↑(shadow N T).card:ℝ) + F.card) * p +
        (T.card:ℝ) * ((j+1)*(108*(N:ℝ)^2)) * q := by
  obtain ⟨S,A,B,K,H,E⟩ := transfer t tc d D w C nn total b a
  refine ⟨S,A,B,K,H,E.trans (add_le_add (add_le_add le_rfl ?_) ?_)⟩
  · apply (sum_le_sum (s:=shadow N T ∪ F) (fun x _ => one x)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le (shadow N T) F) pp
  · have h (e : Site × Site) (he : e ∈ threats N T) :
        mass D w (fun i => C i ×ˢ C i) e ≤ q := by
      obtain ⟨l,r,m⟩ := threat_distinct he
      exact two _ l _ r m
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast threats_bound t u) pq

end Planting
