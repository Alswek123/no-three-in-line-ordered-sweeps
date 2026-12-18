import MaxFinite
import Mathlib.Data.Nat.Find

namespace MCap

lemma last_fit (f : ℕ → ℕ) (hf : ∀ i, i ≤ f i) {s n : ℕ} (hs : f s ≤ n) :
    ∃ i : ℕ, s ≤ i ∧ f i ≤ n ∧ n < f (i+1) := by
  let p := fun i => f i ≤ n
  have sn : s ≤ n := (hf s).trans hs
  let i := Nat.findGreatest p n
  refine ⟨i, Nat.le_findGreatest (P := p) sn hs, Nat.findGreatest_spec (P := p) sn hs, ?_⟩
  by_contra! e
  exact Nat.findGreatest_is_greatest (P := p) (Nat.lt_succ_self i) ((hf _).trans e) e

lemma prime_frame {s n : ℕ} (hs : 1 ≤ s) (hn : 8000*s^3 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ s ≤ p ∧ Frame p n := by
  have b (i : ℕ) : i ≤ 8000*i^3 := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) i
    omega
  obtain ⟨i,hi,lo,up⟩ := last_fit _ b hn
  obtain ⟨p,hp,ip,pi⟩ := Nat.exists_prime_lt_and_le_two_mul i (by omega)
  refine ⟨p,hp,by omega,hp.pos,?_,?_⟩
  · apply le_trans _ lo
    have := Nat.pow_le_pow_left pi 3
    nlinarith only [this]
  · apply up.le.trans
    have := Nat.pow_le_pow_left (by omega : i+1 ≤ p) 3
    omega

def budget (r : ℕ) := (2^(r^2))^8

lemma budget_ge (r : ℕ) : r ≤ budget r := by
  have a := Nat.le_self_pow (by decide : 2 ≠ 0) r
  have b := Nat.lt_two_pow_self (n:=r^2)
  exact (a.trans b.le).trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)

def start (k : ℕ) : ℕ := 1536*(2*k)^8*16^4

variable {p k r D : ℕ}

lemma fit_scale (st : start k ≤ r) (db : D ≤ 2^(r^2)) (pb : budget r ≤ p) :
    2*k*D ≤ p ∧ 1536*(2*k)^8*(16*D)^4 ≤ p := by
  let a := 2^(r^2)
  have ap : 0 < a := by unfold a; positivity
  have sm : start k ≤ a :=
    st.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) r).trans Nat.lt_two_pow_self.le)
  have km : 2*k ≤ a := by
    have := Nat.le_self_pow (by decide : 8 ≠ 0) (2*k)
    unfold start at sm
    omega
  constructor
  · exact (Nat.mul_le_mul km db).trans (by
      rw [← sq]; exact (Nat.pow_le_pow_right ap (by decide : 2 ≤ 8)).trans pb)
  · calc
      _ = start k * D^4 := by unfold start; ring
      _ ≤ a*a^4 := Nat.mul_le_mul sm (Nat.pow_le_pow_left db _)
      _ = a^5 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right ap (by decide : 5 ≤ 8)).trans pb

theorem choose_parameters (hp : p.Prime) (hk : 100 ≤ k) (dp : 0 < D)
    (small : 2*k*D ≤ p) (room : 1536*(2*k)^8*(16*D)^4 ≤ p) :
    ∃ q m : ℕ, Good p q m ∧ k*m ≤ p ∧ p ≤ 2*k*m ∧
      D ∣ q ∧ 2*D ≤ m ∧ 1536*p^7*(16*D)^4 ≤ m^8 := by
  have kp : 0 < k := by omega
  have kp' := Nat.le_mul_of_pos_right (2*k) dp
  let m := p/k
  have dm : 2*D ≤ m := (Nat.le_div_iff_mul_le kp).mpr (by rwa [mul_right_comm])
  have km : k*m ≤ p := Nat.mul_div_le _ _
  have pk : p ≤ 2*k*m := div_scale kp (by omega)
  have sp : 2*D ≤ p := by
    have := Nat.le_mul_of_pos_left m kp
    omega
  let q := D*((p-1)/D)
  have qh : q < p := by
    have : q ≤ p-1 := Nat.mul_div_le _ _
    omega
  have ql : p ≤ 2*q := by
    have a : q+(p-1)%D = p-1 := Nat.div_add_mod _ _
    have b := Nat.mod_lt (p-1) dp
    omega
  refine ⟨q,m,⟨hp,by omega,(Nat.mul_le_mul_right _ hk).trans km,ql,qh⟩,km,pk,
    dvd_mul_right _ _,dm,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*k)^8 by positivity)
  calc
    _ = p^7*(1536*(2*k)^8*(16*D)^4) := by ring
    _ ≤ p^7*p := Nat.mul_le_mul_left _ room
    _ = p^8 := by ring
    _ ≤ (2*k*m)^8 := Nat.pow_le_pow_left pk _
    _ = _ := mul_pow _ _ _

end MCap
