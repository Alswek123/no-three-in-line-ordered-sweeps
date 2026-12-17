import CyclicCap

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

abbrev Point := ℤ × ℤ

/-- The labels are arbitrary, with no restriction on repetitions. -/
def Avoid (m : ℕ) (P : I → Point) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ (m:ℤ) ∣ det (P i) (P j) (P k)

/-- Uniform limit on the number of labels. -/
def Limit (m t : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (P : I → Point), Avoid m P → Fintype.card I ≤ t

def red (m : ℕ) (P : I → Point) (i : I) : ZMod m × ZMod m :=
  ((P i).1,(P i).2)

variable {P : I → Point}

theorem vanishes (m : ℕ) (P : I → Point) (i j k : I) :
    det (red m P i) (red m P j) (red m P k) = 0 ↔
      (m:ℤ) ∣ det (P i) (P j) (P k) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [red,det,Int.cast_sub,Int.cast_mul]

theorem Avoid.restrict (h : Avoid m P) (f : K → I) (hf : Function.Injective f) :
    Avoid m (P ∘ f) :=
  fun i j k ij ik jk => h (f i) (f j) (f k) (hf.ne ij) (hf.ne ik) (hf.ne jk)

theorem reduce_to (h : ∀ {I : Type} [Fintype I] (P : I → Point), Avoid m P →
    Fintype.card I = t+1 → False) : Limit m t := by
  intro I _ P a
  by_contra! big
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (t+1)) ≤ Fintype.card I by rw [Fintype.card_fin];omega)
  exact h _ (a.restrict f f.injective) (Fintype.card_fin _)

theorem Limit.weaken (h : Limit m t) (ht : t ≤ n) : Limit m n := by
  intro I _ P a
  exact (h P a).trans ht

theorem Avoid.separated [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (h : Avoid (p*q) P) : Separated (red p P) (red q P) := by
  intro i j k ij ik jk hp hq
  apply h i j k ij ik jk
  rw [Nat.cast_mul]
  exact (Nat.isCoprime_iff_coprime.mpr cop).mul_dvd
    ((vanishes p P i j k).mp hp) ((vanishes q P i j k).mp hq)

theorem Avoid.asCap [Fact p.Prime] (a : Avoid p P) : Cap (red p P) :=
  fun i j k ij ik jk e => a i j k ij ik jk ((vanishes _ _ _ _ _).mp e)

theorem prime (hp : p.Prime) (h : 3 ≤ p) : Limit p (p+1) := by
  letI : Fact p.Prime := ⟨hp⟩
  intro I _ P a
  simpa only [ZMod.card] using a.asCap.bound (by rw [ZMod.card];exact hp.odd_of_ne_two (by omega))

theorem large_pair (hp : p.Prime) (hq : q.Prime) (h : 5 ≤ p) (pq : p < q) :
    Limit (p*q) (p*q-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  apply reduce_to
  intro I _ P a hc
  have cop := (Nat.coprime_primes hp hq).mpr pq.ne
  have pos := Nat.mul_pos hp.pos hq.pos
  exact separated_false (a.separated cop) (by rw [ZMod.card,ZMod.card];omega)
    (by rwa [ZMod.card]) (by rwa [ZMod.card,ZMod.card])

def fiber [Fintype I] (f : I → K) (x : K) : Finset I := univ.filter (fun i => f i = x)

theorem mem_fiber [Fintype I] {i : I} {f : I → K} {x : K} :
    i ∈ fiber f x ↔ f i = x := by simp [fiber]

theorem total [Fintype I] [Fintype K] (f : I → K) :
    ∑ x, (fiber f x).card = Fintype.card I := by
  simpa only [fiber,card_univ] using
    (card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm

theorem uniform [Fintype I] [Fintype K] (f : I → K) (h : ∀ x, (fiber f x).card ≤ t) :
    Fintype.card I ≤ Fintype.card K * t := by
  rw [← total f]
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s:=univ) (fun x _ => h x)

end LatticeAreas
