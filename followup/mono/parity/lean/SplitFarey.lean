import SplitClass

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! Every reduced fraction with denominator in [H,2H) occupies
a different interval of length 1/(4H^2), with an arbitrary starting offset. -/

abbrev Fr := ℕ × ℕ

def value (p : Fr) : ℝ := (p.1 : ℝ) / p.2

def Reduced (H : ℕ) (p : Fr) : Prop :=
  0 < p.2 ∧ H ≤ p.2 ∧ p.2 < 2*H ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2

theorem unique_reduced {H : ℕ} {p q : Fr} (hp : Reduced H p) (hq : Reduced H q)
    (e : p.1*q.2 = q.1*p.2) : p = q := by
  have u : p.2 ∣ q.2 := hp.2.2.2.2.symm.dvd_of_dvd_mul_left
    (e.symm ▸ (dvd_mul_left p.2 q.1))
  have v : q.2 ∣ p.2 := hq.2.2.2.2.symm.dvd_of_dvd_mul_left
    (e ▸ (dvd_mul_left q.2 p.1))
  have eq := Nat.dvd_antisymm u v
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.1 (by rw [← e, eq])) eq

theorem ordered_gap {H : ℕ} {p q : Fr}
    (hp : Reduced H p) (hq : Reduced H q) (h : p.1*q.2 < q.1*p.2) :
    1 ≤ 4*(H:ℝ)^2*(value q - value p) := by
  have ha : (0:ℝ) < p.2 := by exact_mod_cast hp.1
  have hb : (0:ℝ) < q.2 := by exact_mod_cast hq.1
  have hj : (p.1:ℝ)*q.2 + 1 ≤ (q.1:ℝ)*p.2 := by exact_mod_cast h
  have hu : (p.2:ℝ) ≤ 2*H := by exact_mod_cast hp.2.2.1.le
  have hv : (q.2:ℝ) ≤ 2*H := by exact_mod_cast hq.2.2.1.le
  have hmul : (p.2:ℝ)*q.2 ≤ 4*(H:ℝ)^2 := by
    nlinarith only [mul_le_mul hu hv hb.le (by positivity)]
  have he : (p.2:ℝ)*q.2*(value q-value p) = q.1*(p.2:ℝ) - p.1*(q.2:ℝ) := by
    unfold value
    field_simp
    ring
  have hn : 0 ≤ value q-value p := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (p.2:ℝ)*q.2)
    linarith
  exact le_trans (by linarith only [he,hj] : 1 ≤ (p.2:ℝ)*q.2*(value q-value p))
    (mul_le_mul_of_nonneg_right hmul hn)

def cell (H : ℕ) (x : ℝ) (p : Fr) : ℤ := ⌊4*(H:ℝ)^2*(value p-x)⌋

theorem cell_mono {H : ℕ} {p q : Fr}
    (hp : Reduced H p) (hq : Reduced H q) (h : p.1*q.2 < q.1*p.2) (x : ℝ) :
    cell H x p < cell H x q := by
  unfold cell
  rw [Int.lt_floor_iff]
  linarith only [Int.floor_le (4*(H:ℝ)^2*(value p-x)),ordered_gap hp hq h]

theorem cell_unique {H : ℕ} {p q : Fr}
    (hp : Reduced H p) (hq : Reduced H q) {x : ℝ} (h : cell H x p = cell H x q) :
    p = q := by
  rcases lt_trichotomy (p.1*q.2) (q.1*p.2) with a|a|a
  · exact False.elim ((cell_mono hp hq a x).ne h)
  · exact unique_reduced hp hq a
  exact False.elim ((cell_mono hq hp a x).ne h.symm)

abbrev Strip := ℝ × ℝ
def inside (B : Strip) (z : ℝ) := B.1 ≤ z ∧ z ≤ B.1 + B.2

theorem strip_card {ι : Type} {G : Finset ι} {H : ℕ} {B : Strip}
    (fr : ι → Fr) (red : ∀ i ∈ G, Reduced H (fr i))
    (inj : Set.InjOn fr (↑G)) (hw : 0 ≤ B.2)
    (rule : ∀ i ∈ G, inside B (value (fr i))) :
    (G.card:ℝ) ≤ 1+4*(H:ℝ)^2*B.2 := by
  let m := ⌊4*(H:ℝ)^2*B.2⌋
  have nm : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  let f := cell H B.1 ∘ fr
  have mem : ∀ i ∈ G, f i ∈ Icc 0 m := by
    intro i hi
    obtain ⟨lo,hi⟩ := rule i hi
    exact mem_Icc.mpr ⟨Int.floor_nonneg.mpr
      (mul_nonneg (by positivity) (by linarith)),Int.floor_mono
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩
  have uniq : Set.InjOn f (↑G) := by
    intro i hi j hj e
    exact inj hi hj (cell_unique (red i hi) (red j hj) e)
  have a := card_le_card_of_injOn f mem uniq
  rw [Int.card_Icc] at a
  have h : (G.card:ℤ) ≤ m+1 := by omega
  have t : (G.card:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast h
  have u : (m:ℝ) ≤ 4*(H:ℝ)^2*B.2 := Int.floor_le _
  linarith

end Layers
end Reveal
