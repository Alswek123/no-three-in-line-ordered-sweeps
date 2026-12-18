import Bundle

namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {V : Type} [DecidableEq V]

variable [Fintype V] {m : ℝ} {I : Book V → Prop}

def Terminal (I : Book V → Prop) := {s : Book V // I s ∧ s.used = univ}

def Legal (m : ℝ) (s : Book V) (i : V) (p : ℝ) (a : V → Prop) :=
  i ∉ s.used ∧ (∀ v ∈ s.used, ¬ a v) ∧ 0 ≤ p ∧ p ≤ 1/20 ∧ p ≤ s.q m i

def Viable (m : ℝ) (I : Book V → Prop) :=
  ∀ s, I s → s.used ≠ univ → ∃ i p a, Legal m s i p a ∧
    I (s.put i p a false) ∧ (0 < p → I (s.put i p a true))

def Falls (m : ℝ) (F : Book V → ℝ) :=
  ∀ s i p a, Legal m s i p a →
    p * F (s.put i p a true) + (1-p) * F (s.put i p a false) ≤ F s

structure Average (I : Book V → Prop) (m : ℝ) (s : Book V)
    (E : (Terminal I → ℝ) → ℝ) : Prop extends Mom.Positive E where
  one : E (fun _ => 1) = 1
  drop : ∀ F, Falls m F → E (fun z => F z.val) ≤ F s

theorem average_exists (rule : Viable m I) (s : Book V) (hs : I s) :
    ∃ E, Average I m s E := by
  suffices H : ∀ k : ℕ, ∀ s : Book V, I s → Fintype.card V ≤ s.used.card + k →
      ∃ E, Average I m s E from H (Fintype.card V) s hs (Nat.le_add_left _ _)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu hk
    by_cases e : u.used = univ
    · let z : Terminal I := ⟨u,hu,e⟩
      exact ⟨fun f => f z, ⟨⟨fun h => h z,fun _ _ => rfl,fun _ _ => rfl⟩,
        rfl,fun _ _ => le_rfl⟩⟩
    obtain ⟨i,p,a,hL,hf,ht⟩ := rule _ hu e
    have card := card_insert_of_not_mem hL.1
    have b := card_le_univ (insert i u.used)
    have room (x : Bool) : Fintype.card V ≤ (u.put i p a x).used.card + (k-1) := by
      simp only [Book.put,card]
      omega
    obtain ⟨E₀,A₀⟩ := ih (k-1) (by omega) _ hf (room false)
    have hp := hL.2.2.1
    have hu' := hL.2.2.2.1
    rcases hp.eq_or_lt with eq|pos
    · refine ⟨E₀,⟨A₀.toPositive,A₀.one,?_⟩⟩
      intro F hF
      apply (A₀.drop _ hF).trans
      simpa [←eq] using hF _ _ _ _ hL
    obtain ⟨E₁,A₁⟩ := ih (k-1) (by omega) _ (ht pos) (room true)
    have nn : 0 ≤ 1-p := by linarith
    refine ⟨fun f => p * E₁ f + (1-p)* E₀ f, ⟨⟨?_,?_,?_⟩,?_,?_⟩⟩
    · intro f g h
      exact add_le_add (mul_le_mul_of_nonneg_left (A₁.mono h) hp)
        (mul_le_mul_of_nonneg_left (A₀.mono h) nn)
    · intro f g
      rw [A₁.add,A₀.add]
      ring
    · intro c f
      rw [A₁.scale,A₀.scale]
      ring
    · rw [A₁.one,A₀.one]
      ring
    · intro F hF
      exact (add_le_add (mul_le_mul_of_nonneg_left (A₁.drop _ hF) hp)
        (mul_le_mul_of_nonneg_left (A₀.drop _ hF) nn)).trans (hF _ _ _ _ hL)

variable {E : (Terminal I → ℝ) → ℝ}

lemma Average.const (P : Average I m zeroBook E) (c : ℝ) : E (fun _ => c) = c := by
  simpa [P.one] using P.scale c (fun _ => 1)

lemma Average.preserve (P : Average I m zeroBook E) (F : Book V → ℝ)
    (h : ∀ s i p a, Legal m s i p a →
      p * F (s.put i p a true) + (1-p) * F (s.put i p a false) = F s) :
    E (fun z => F z.val) = F zeroBook := by
  apply le_antisymm (P.drop _ fun s i p a g => (h s i p a g).le)
  have k := P.drop (fun s => -1 * F s) (by
    intro s i p a g
    dsimp only
    linarith only [h s i p a g])
  rw [P.scale] at k
  dsimp only at k
  linarith

lemma Average.fair (P : Average I m zeroBook E) (v : V) (O : Finset V) :
    E (fun z => z.val.weight m v O) = m := by
  have h := P.preserve (fun s => s.weight m v O) (by
    intro s i p a L
    dsimp only
    rw [Book.put_weight L.1,Book.put_weight L.1]
    have hu := L.2.2.2.1
    by_cases b : a v ∧ i ∉ O
    · have hl : p < 1 := by linarith
      simp [Book.fac,b,exp_fee hl]
      have pos := sub_pos.mpr hl
      field_simp
    · simp [Book.fac,b]
      ring)
  simpa [Book.weight,zeroBook] using h

lemma Average.paid (P : Average I m zeroBook E) (v : V) :
    E (fun z => z.val.X v) = E (fun z => z.val.pay v) := by
  have h := P.preserve (fun s => if v ∈ s.used then s.X v + -1 * s.pay v else 0) (by
    intro s i p a l
    by_cases b : v = i
    · simp [Book.X,Book.put,b,l.1]; ring
    · by_cases hv : v ∈ s.used <;> simp [Book.X,Book.put,b,hv,Function.update_of_ne b]; ring)
  have u (z : Terminal I) : v ∈ z.val.used := by rw [z.property.2]; simp
  simp only [u, if_true, P.add,P.scale] at h
  have hz : v ∉ (zeroBook : Book V).used := by simp [zeroBook]
  rw [if_neg hz] at h
  linarith

theorem Average.joint (P : Average I m zeroBook E) (hm : 0 ≤ m) {J : Type}
    (t : J → Tag V) (S : Finset J)
    (inj : Set.InjOn (fun j => (t j).site) ↑S)
    (mask : ∀ j ∈ S, (t j).win → (t j).omitSet = ∅)
    {r : ℝ} (cap : ∀ z : Terminal I, z.val.charge t S ≤ r) :
    E (fun z => z.val.bundle m t S) ≤ m ^ S.card * Real.exp r := by
  have h := P.drop (fun s => s.disc m t S) (by
    intro s i p a l
    exact Book.disc_step l.1 l.2.1 hm l.2.2.1 l.2.2.2.1 l.2.2.2.2 t S inj mask)
  simp [Book.disc,Book.charge,Book.bundle,Book.view,Book.weight,Book.joint,zeroBook]
    at h
  rw [mul_comm (m ^ _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.exp_pos r).le)
  rw [← P.scale]
  apply P.mono
  intro z
  change z.val.bundle m t S ≤ Real.exp r * z.val.disc m t S
  rw [Book.disc, mul_left_comm, ← Real.exp_add]
  exact le_mul_of_one_le_right (Book.bundle_pos hm _ _ _) (Real.one_le_exp (by linarith [cap z]))

end
end Heil
