import LinePrices

/-! Checking sparse natural vectors against every line of the finite LP. -/
namespace Prellberg.Cert
open Conic
noncomputable section

abbrev Table := List (Point × ℕ)
def units : Table → ℕ
  | [] => 0
  | (_,a)::l => a+units l

def hit : Table → (Point → ℤ) → ℤ → ℕ
  | [],_,_ => 0
  | (q,a)::l,f,i => (if f q=i then a else 0)+hit l f i

def share : Table → Point → ℝ
  | [], _ => 0
  | (q,a)::l, p => (if p=q then (a:ℝ) else 0)+share l p

theorem positive (l : Table) (p : Point) : 0 ≤ share l p := by
  induction l with
  | nil => simp [share]
  | cons q l ih =>
    obtain ⟨q,a⟩ := q
    rw [share]
    exact add_nonneg (by split <;> positivity) ih

theorem total {n : ℕ} {e : ℤ} {l : Table} (ok : ∀ q ∈ l, q.1 ∈ cells n e)
    (f : Point → ℤ) (i : ℤ) :
    (∑ p ∈ cells n e, if f p=i then share l p else 0) = hit l f i := by
  induction l with
  | nil => simp [share,hit]
  | cons q l ih =>
    obtain ⟨q,a⟩ := q
    have m : q ∈ cells n e := ok (q,a) List.mem_cons_self
    have zz (p : Point) :
        (if f p=i then share ((q,a)::l) p else 0) =
        (if p=q then (if f q=i then (a:ℝ) else 0) else 0)+
        (if f p=i then share l p else 0) := by
      by_cases e : p=q
      · subst p
        by_cases h : f q=i <;> simp [share,h]
      simp [share,e]
    simp_rw [zz]
    rw [Finset.sum_add_distrib,ih (fun p hp => ok p (List.mem_cons_of_mem _ hp))]
    simp [m,hit]

theorem complete {n : ℕ} {e : ℤ} {l : Table} (ok : ∀ q ∈ l, q.1 ∈ cells n e) :
    (∑ p ∈ cells n e, share l p) = units l := by
  have s (t : Table) : hit t (fun _ => 0) 0 = units t := by
    induction t with
    | nil => rfl
    | cons q l ih => obtain ⟨q,a⟩ := q; simp [units,hit,ih]
  simpa [s] using total ok (fun _ => 0) 0

def Test (l : Table) (q n : ℕ) (b : ℤ) (f : Point → ℤ) :=
  ∀ j ∈ List.range n, hit l f (b+j) ≤ 2*q

instance checkTest (l : Table) (q n : ℕ) (b : ℤ) (f : Point → ℤ) :
    Decidable (Test l q n b f) := by unfold Test; infer_instance

theorem enough {n : ℕ} {e : ℤ} (l : Table) (q : ℕ) (hq : 0 < q)
    (ok : ∀ a ∈ l, 0 ≤ a.1.1 ∧ a.1.1 < n ∧ 0 ≤ a.1.2 ∧ a.1.2 < n ∧ (a.1.1+a.1.2)%2=e)
    (h₁ : Test l q n 0 Prod.fst) (h₂ : Test l q n 0 Prod.snd)
    (h₃ : Test l q (2*n) 0 U) (h₄ : Test l q (2*n) (-(n:ℤ)) V) :
    (units l:ℝ)/q ∈ attainable n e := by
  have on : ∀ a ∈ l, a.1 ∈ cells n e := by
    intro a ha
    have := ok a ha
    simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico]
    tauto
  let w := fun p => share l p/q
  have pos : (0:ℝ) < q := by exact_mod_cast hq
  have charge {m : ℕ} {b : ℤ} (f : Point → ℤ) (h : Test l q m b f)
      (valid : ∀ p ∈ cells n e, b ≤ f p ∧ f p < b+m) (i : ℤ) :
      (∑ p ∈ cells n e, if f p=i then w p else 0) ≤ 2 := by
    by_cases hi : b ≤ i ∧ i < b+m
    · have c := h (i-b).toNat (List.mem_range.mpr (by omega))
      rw [show b+((i-b).toNat:ℤ)=i by omega] at c
      have d (p : Point) : (if f p=i then w p else 0) =
          (if f p=i then share l p else 0)/q := by unfold w; split <;> simp
      simp_rw [d]
      rw [← Finset.sum_div, total on]
      exact (div_le_iff₀ pos).mpr (by exact_mod_cast c)
    have no (p : Point) (hp : p ∈ cells n e) : f p ≠ i := by
      have := valid p hp
      omega
    rw [Finset.sum_eq_zero (fun p hp => if_neg (no p hp))]
    norm_num
  refine ⟨w,⟨fun p _ => div_nonneg (positive l p) pos.le,charge _ h₁ ?_,charge _ h₂ ?_,
        charge _ h₃ ?_,charge _ h₄ ?_⟩,?_⟩
  all_goals try
    intro p hp
    simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at hp
    try simp only [U,V]
    omega
  simp only [w,← Finset.sum_div,complete on]

theorem fixed {n : ℕ} {e : ℤ} (he : e=0 ∨ e=1) (L : Sheet) (k : ℕ) (hk : 0 < k)
    (t : ∀ p ∈ cells n e, k ≤ L.pay p) (b : (L.cost:ℝ)/k ∈ attainable n e) :
    Lmono n e = (L.cost:ℝ)/k := by
  have h : IsGreatest (attainable n e) (Lmono n e) := by
    rw [values_eq n he,lp_eq n he]
    exact Board.Grid.maximum n e
  refine le_antisymm ?_ (h.2 b)
  obtain ⟨w,hw,eq⟩ := h.1
  rw [← eq,le_div_iff₀ (by exact_mod_cast hk),mul_comm,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun p hp =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast t p hp) (hw.1 p hp))).trans (L.bound hw)

end
end Prellberg.Cert
