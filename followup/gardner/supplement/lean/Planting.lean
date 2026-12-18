import SeedScale
import Mathlib.Tactic.FieldSimp

/-! A prescribed cap can be retained at a quantitative cost. -/
namespace Planting
open Fifths Finset Real
noncomputable section

variable {N j : ℕ} {T : Finset Site}

theorem shadow_and_count {A : ℝ} (a : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ N ≥ K, 0 < N ∧
      ∀ T : Finset Site, T ⊆ board N → Cap T →
        (T.card:ℝ) ≤ (N:ℝ)^((4:ℝ)/5) * exp (-C*rate N) →
        ((shadow N T).card:ℝ) ≤ (N:ℝ)^2 * exp (-A*rate N) ∧
        ∃ j : ℕ, N ≤ 2^j ∧ (T.card:ℝ) * (j+1) ≤ N * exp (-A*rate N) := by
  let E := gridExp 2
  let C := (E:ℝ)+A+4
  have c : 0 < C := by unfold C; positivity
  obtain ⟨k,h⟩ := shadow_power
  obtain ⟨b,r⟩ := exists_nat_gt (exp (exp (10*C)))
  refine ⟨C,c,k+b+1,fun N hn => ?_⟩
  have p : 0 < N := by omega
  obtain ⟨v,g⟩ := small_rate p c (r.le.trans (Nat.cast_le.mpr (by omega)))
  refine ⟨p, fun T s tc t => ?_⟩
  obtain ⟨m,pm,w,f⟩ := h N (by omega) T s tc
  have big : A+4 ≤ C := by
    unfold C
    linarith only [Nat.cast_nonneg (α:=ℝ) E]
  exact ⟨shadow_scale p a.le w pm v (E:=E) (C:=C) le_rfl f (seed_padding p g t),
    bits m 8, (w.bits_le pm).1, seed_count_scale p w pm v big t⟩

lemma scale_cost (n : 0 < N) {f k z : ℕ} {P Q R : ℝ} (p : 0 ≤ P) (q : 0 ≤ Q)
    (u : (z:ℝ) ≤ (N:ℝ)^2 * R) (v : (k:ℝ) * (j+1) ≤ N * R) :
    ((z:ℝ)+f) * (P/N) + k * ((j+1)*(108*(N:ℝ)^2)) * (Q/N^2) ≤
    f * (P/N) + (P+108*Q)*N*R := by
  have np : (0:ℝ) < N := by exact_mod_cast n
  calc
    _ = f * (P/N) + z * (P/N) + (k * (j+1):ℝ) * (108*Q) := by
      field_simp
      ring
    _ ≤ f * (P/N) + ((N:ℝ)^2*R) * (P/N) + (N*R) * (108*Q) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right u (by positivity)))
        (mul_le_mul_of_nonneg_right v (by positivity))
    _ = _ := by field_simp; ring

/-- Uniform transfer for any finite law on caps with the two inclusion bounds.
The constants do not depend on the law, the forbidden sites or the seed. -/
theorem prescribed {A : ℝ} (a : 0 < A) :
    ∃ L : ℝ, 0 < L ∧ ∃ K : ℕ, ∀ N ≥ K, ∀ T F : Finset Site,
    T ⊆ board N → Cap T → Disjoint T F →
    (T.card:ℝ) ≤ (N:ℝ)^((4:ℝ)/5) * exp (-L*rate N) →
    ∀ (ι : Type) (D : Finset ι) (w : ι → ℝ) (C : ι → Finset Site),
    (∀ i ∈ D, 0 ≤ w i) → (∑ i ∈ D, w i) = 1 →
    (∀ i ∈ D, C i ⊆ board N) → (∀ i ∈ D, Cap (C i)) →
    ∀ P Q : ℝ, 0 ≤ P → 0 ≤ Q →
    (∀ x, mass D w C x ≤ P/N) →
    (∀ x ∈ board N, ∀ y ∈ board N, y ≠ x →
      mass D w (fun i => C i ×ˢ C i) (x,y) ≤ Q/N^2) →
    ∃ S : Finset Site, T ⊆ S ∧ S ⊆ board N ∧ Cap S ∧ Disjoint S F ∧
      (T.card:ℝ) + (∑ i ∈ D, w i * (C i).card) ≤ (S.card:ℝ) +
        F.card * (P/N) + (P+108*Q)*N*exp (-A*rate N) := by
  obtain ⟨L,l,K,h⟩ := shadow_and_count a
  refine ⟨L,l,K,?_⟩
  intro N hn T F t tc d size ι D w C nn total b c P Q p q one two
  obtain ⟨n,e⟩ := h N hn
  obtain ⟨u,j,r,v⟩ := e T t tc size
  obtain ⟨S,st,bs,cs,ds,g⟩ := transfer_bound r t tc d D w C nn total b c
    (p:=P/N) (q:=Q/N^2) (by positivity) (by positivity) one two
  refine ⟨S,st,bs,cs,ds,g.trans ?_⟩
  rw [add_assoc, add_assoc (S.card:ℝ)]
  exact add_le_add le_rfl (scale_cost n p q u v)

end
end Planting
