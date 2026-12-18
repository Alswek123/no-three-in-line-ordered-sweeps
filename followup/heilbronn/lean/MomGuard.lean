import MomCharge
import RiskDual
import RiskWitness

namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {Ω : Type*} {n B H R K L : ℕ} {v w : Site n}
variable {X Y : Site n → Ω → ℝ} {m β C : ℝ} {E : (Ω → ℝ) → ℝ}

def commonBudget (n B R : ℕ) : ℝ :=
  (4*(B:ℝ)+1)*(2*n+1)*(2*B+1)*(1+n/(R:ℝ))

def dualBudget (n B H R K L : ℕ) : ℝ :=
  Risk.vCap B H K ^ 2 * ((((2*(L:ℝ)+1)^2+K*3)^2 + 2*((K*3:ℝ)*n+24*n*(1+Real.log n))/L)
    + 2*(K*3)*(2*B)*(n/(R:ℝ)+1))

def qBudget (n B H R K L : ℕ) (m β : ℝ) :=
  guardBudget m β (Risk.vCap B H K) (dualBudget n B H R K L) (commonBudget n B R) K

def dualAccount (B H R : ℕ) (v w : Site n) (X Y : Site n → Ω → ℝ) : Ω → ℝ :=
  account (univ \ line v w) (Risk.wit B R v) (Risk.wit B R w)
    (fun i => height v i ≤ H) (fun i => height w i ≤ H) X Y

lemma not_wit (B R : ℕ) (v i : Site n) : i ∉ Risk.wit B R v i := by
  simp [Risk.wit]

lemma common_bound (B : ℕ) (hvw : v ≠ w) (hr : 0 < R) :
    Both (univ \ line v w) (Risk.wit B R v) (Risk.wit B R w) ≤ commonBudget n B R := by
  let U := (univ \ line v w).sigma fun i => Risk.wit B R v i ∩ Risk.wit B R w i
  let f : (Σ _ : Site n, Site n) → Site n × Site n := fun x => (x.1, x.2)
  have he : (U.image f).card = U.card := by
    apply card_image_of_injective
    rintro ⟨i,r⟩ ⟨j,s⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  have hu (p : Site n × Site n) (hp : p ∈ U.image f) :
      R < height p.1 p.2 ∧ (area p.1 p.2 v).natAbs ≤ B ∧ (area p.1 p.2 w).natAbs ≤ B := by
    obtain ⟨⟨i,r⟩, h, rfl⟩ := mem_image.mp hp
    obtain ⟨hi, hboth⟩ := mem_sigma.mp h
    obtain ⟨hv, hw⟩ := mem_inter.mp hboth
    obtain ⟨hne, _, hvb, hx⟩ := (mem_filter.mp hv).2
    obtain ⟨_, _, hwb, hy⟩ := (mem_filter.mp hw).2
    refine ⟨?_, hvb, hwb⟩
    rcases hx with hx|hx
    · rcases hy with hy|hy
      · have hl := geo_rebase_line (Ne.symm hne) (geo_mem_line.mpr hx) (geo_mem_line.mpr hy) hvw
        exact ((mem_sdiff.mp hi).2 (hl ▸ geo_line_start i r)).elim
      · exact hy.2.2
    · exact hx.2.2
  have h := Risk.common_card hvw hr hu
  rw [he] at h
  have he' : Both (univ \ line v w) (Risk.wit B R v) (Risk.wit B R w) = (U.card : ℝ) := by
    simp only [U, Both, card_sigma, Nat.cast_sum]
  rw [he']
  refine le_trans (Nat.cast_le.mpr h) ?_
  unfold commonBudget
  push_cast
  have hd : ((n/R:ℕ):ℝ) ≤ n/(R:ℝ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self n R
  gcongr

lemma qBudget_nonneg (B H R K L : ℕ) (hn : 1 ≤ n) (hm : 0 ≤ m) (hb : 0 ≤ β) :
    0 ≤ qBudget n B H R K L m β := by
  have h1 := (Risk.vCap_pos B H K).le
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  unfold qBudget guardBudget dualBudget commonBudget
  positivity

lemma side_vol (B H R : ℕ) (m : ℝ) (S : Finset (Site n)) (v i : Site n) :
    side (cost m S) (Risk.wit B R v) (fun j => height v j ≤ H) i = Risk.vol B H R m S v i := by
  unfold side Risk.vol cost
  congr 2

theorem guard_moment (P : Positive E) (T : Trials X Y m β)
    (hn : m*n ≤ 2) (hm1 : m ≤ 1) (hC : 0 ≤ C)
    (B H : ℕ) (hvw : v ≠ w) (hr : 0 < R) (hl : 0 < L)
    (joint : ∀ s : Finset (Site n × Bool), Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s →
      s.card ≤ K * 3 → E (fun ω => ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * C) :
    E (fun ω => dualAccount B H R v w X Y ω ^ K) ≤ C * (qBudget n B H R K L m β) ^ K := by
  let I := univ \ line v w
  let U := Risk.wit B R v
  let W := Risk.wit B R w
  let p := fun i => height v i ≤ H
  let q := fun i => height w i ≤ H
  let A := names I (offered U p) (offered W q)
  have hU : ∀ i ∈ I, i ∉ U i := fun i _ => not_wit _ _ _ _
  have hW : ∀ i ∈ I, i ∉ W i := fun i _ => not_wit _ _ _ _
  have hn1 : 1 ≤ n := Nat.zero_lt_of_lt v.1.isLt
  have f (S : Finset (Site n)) (hs : S.card ≤ K * 3) :
      (∑ g ∈ A, T.atoms.price S (tickets g)) ≤ qBudget n B H R K L m β := by
    refine account_price T (Risk.vCap_pos _ _ _).le hU hW hs ?_ ?_ ?_
      (common_bound B hvw hr) hm1
    · intro i hi
      have hvi : v ≠ i := by rintro rfl; exact (mem_sdiff.mp hi).2 (geo_line_start _ _)
      unfold U p
      rw [side_vol]
      exact Risk.vol_le (B := B) (H := H) (R := R) T.hm hn hs hvi
    · intro i hi
      have hwi : w ≠ i := by rintro rfl; exact (mem_sdiff.mp hi).2 (geo_line_end _ _)
      unfold W q
      rw [side_vol]
      exact Risk.vol_le (B := B) (H := H) (R := R) T.hm hn hs hwi
    · unfold U p W q
      simp_rw [side_vol]
      exact Risk.vol_dual (B := B) (H := H) T.hm hn hs hvw hr hl
  have j (s : Finset (Site n × Bool)) (hs : Ready T.atoms (fun _ => True) s)
      (hc : s.card ≤ K * 3) :
      E (fun ω => (1 : ℝ) * T.atoms.obsProd s ω) ≤ T.atoms.massProd s * C := by
    simpa only [one_mul, Trials.obs, Trials.mass] using joint s hs.distinct hc
  refine le_trans ?_ (crude P (fun _ => zero_le_one)
    (names_layout T I (offered U p) (offered W q))
    (qBudget_nonneg B H R K L hn1 T.hm T.hb) hC j f)
  apply P.mono
  intro ω
  rw [one_mul]
  exact pow_le_pow_left₀ (account_pos T _ _ _ _ _ ω) (account_bound T p q hU hW ω) K

end
end Heil.Mom
