import OddLower

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

theorem const_td {p : Bi K} (h : td p = 0) :
    p = C (C ((p.coeff 0).coeff 0)) := by
  ext i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp
    simp [coeff_C,hj,td_le.mp h.le 0 j (by omega)]
  simp [coeff_C,hi,td_le.mp h.le i j (by omega)]

theorem unit_td {p : Bi K} (hp : p ≠ 0) (h : td p = 0) : IsUnit p := by
  have hh := const_td h
  rw [hh,isUnit_C,isUnit_C,isUnit_iff_ne_zero]
  intro hz
  apply hp
  rw [hh,hz,map_zero,map_zero]

variable {ι : Type*}
namespace Data
variable (R : Data ι K)

theorem err_mul (i : ι) (g u a : Bi K) :
    R.err i (a*g) (a*u) = a.eval (R.L.line i) * R.err i g u := by
  simp only [err,eval_mul]
  ring

theorem reduce_fit {s : Finset ι} {a b g u : Bi K}
    (hr : IsRelPrime a b) (ha : R.fit s (a*g) (a*u))
    (hb : R.fit s (b*g) (b*u)) : R.fit s g u := by
  intro i hi
  by_contra hn
  have x := ha i hi
  have y := hb i hi
  rw [R.err_mul] at x y
  have hx : R.L.eqn i ∣ a :=
    dvd_iff_isRoot.mpr ((mul_eq_zero.mp x).resolve_right hn)
  have hy : R.L.eqn i ∣ b :=
    dvd_iff_isRoot.mpr ((mul_eq_zero.mp y).resolve_right hn)
  exact not_isUnit_X_sub_C (R.L.line i) (hr hx hy)

theorem both_nonzero {s : Finset ι} {e : ℕ} {g u : Bi K}
    (he : e < s.card) (hg : td g ≤ e) (hu : td u ≤ e)
    (fit : R.fit s g u) (hne : g ≠ 0 ∨ u ≠ 0) : g ≠ 0 ∧ u ≠ 0 := by
  constructor
  · intro h
    apply hne.resolve_left (not_not.mpr h)
    apply R.L.small_zero s _ (lt_of_le_of_lt hu he)
    intro i hi
    have z := fit i hi
    simpa [err,h,R.Tn i] using z
  · intro h
    apply hne.resolve_right (not_not.mpr h)
    apply R.L.small_zero s _ (lt_of_le_of_lt hg he)
    intro i hi
    have z := fit i hi
    simpa [err,h,R.Dn i] using z

structure Least (s : Finset ι) (e : ℕ) (g u : Bi K) : Prop where
  deg : e < s.card
  left : td g ≤ e
  right : td u ≤ e
  ok : R.fit s g u
  gn : g ≠ 0
  un : u ≠ 0
  min : ∀ n, R.Nonzero s n → e ≤ n

theorem choose_least {s : Finset ι} {d : ℕ} (hd : d < s.card)
    (hn : R.Nonzero s d) : ∃ e ≤ d, ∃ g u,R.Least s e g u := by
  have hex : ∃ n,R.Nonzero s n := ⟨d,hn⟩
  let e := Nat.find hex
  have hel : e ≤ d := Nat.find_min' hex hn
  have he := lt_of_le_of_lt hel hd
  obtain ⟨g,u,hg,hu,hf,hne⟩ := Nat.find_spec hex
  obtain ⟨gn,un⟩ := R.both_nonzero he hg hu hf hne
  exact ⟨e,hel,g,u,he,hg,hu,hf,gn,un,fun _ h => Nat.find_min' hex h⟩

theorem minimal_multiple {s : Finset ι} {e : ℕ} {g u A B : Bi K}
    (h : R.Least s e g u) (hab : R.fit s A B) (hc : A*u = B*g) :
    ∃ w, A = w*g ∧ B = w*u := by
  obtain ⟨a,b,z,hr,h1,h2⟩ := UniqueFactorizationMonoid.exists_reduced_factors u h.un B
  have zn : z ≠ 0 := left_ne_zero_of_mul (h1.symm ▸ h.un : z*a ≠ 0)
  have an : a ≠ 0 := right_ne_zero_of_mul (h1.symm ▸ h.un : z*a ≠ 0)
  have rel : a*A=b*g := by
    apply mul_left_cancel₀ zn
    calc
      z * (a*A) = A*u := by rw [← h1]; ring
      _ = B*g := hc
      _ = z*(b*g) := by rw [← h2]; ring
  have dv : a ∣ g := hr.dvd_of_dvd_mul_left ⟨A,rel.symm⟩
  obtain ⟨y,hy⟩ := dv
  have yn : y ≠ 0 := right_ne_zero_of_mul (hy ▸ h.gn : a*y ≠ 0)
  have hh : A=b*y := by
    apply mul_left_cancel₀ an
    rw [rel,hy]; ring
  have hz : u=a*z := by rw [mul_comm,h1]
  have hb : B=b*z := by rw [mul_comm,h2]
  have hf : R.fit s y z := R.reduce_fit hr (by rw [← hy,← hz]; exact h.ok)
    (by rw [← hh,← hb]; exact hab)
  have hmin := h.min (max (td y) (td z)) ⟨y,z,le_max_left _ _,le_max_right _ _,
    hf,Or.inl yn⟩
  have hgy := h.left
  have huz := h.right
  rw [hy,td_mul an yn] at hgy
  rw [hz,td_mul an zn] at huz
  have ha := unit_td an (by omega)
  obtain ⟨w,hw⟩ := (ha.dvd : a ∣ b)
  exact ⟨w,by rw [hh,hy,hw]; ring,by rw [hb,hz,hw]; ring⟩

end Data
end OddSecants
