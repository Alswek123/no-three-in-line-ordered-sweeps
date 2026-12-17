import PowRoom
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
/-! Families of cyclic directions and lower bounds on their pair multiplicities. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}


def Agree (d : ℕ) (P Q : Pt) : Prop :=
  (d:ℤ) ∣ Q.1-P.1 ∧ (d:ℤ) ∣ Q.2-P.2

lemma agree_prod (hc : m.Coprime n) (hm : i ∣ m) (hn : j ∣ n) :
    Agree (i*j) P Q ↔ Agree i P Q ∧ Agree j P Q := by
  have co : IsCoprime (i:ℤ) (j:ℤ) := Nat.isCoprime_iff_coprime.mpr
    ((hc.of_dvd_left hm).of_dvd_right hn)
  simp only [Agree,Nat.cast_mul]
  exact ⟨fun h => ⟨⟨dvd_trans (dvd_mul_right _ _) h.1,dvd_trans (dvd_mul_right _ _) h.2⟩,
    dvd_trans (dvd_mul_left _ _) h.1,dvd_trans (dvd_mul_left _ _) h.2⟩,
    fun h => ⟨co.mul_dvd h.1.1 h.2.1,co.mul_dvd h.1.2 h.2.2⟩⟩

structure Frame (m n : ℕ) where
  Idx : Type
  dirs : Finset Idx
  hits : Pt → Pt → Finset Idx
  sub : ∀ P Q, hits P Q ⊆ dirs
  joined : ∀ P Q R u, u ∈ hits P Q → u ∈ hits P R → Line m n P Q R

def Frame.w (F : Frame m n) (P Q : Pt) : ℝ := (F.hits P Q).card

def Frame.cross (F : Frame m n) (G : Frame h h)
    (hc : m.Coprime h) (hm : n ∣ m) : Frame (m*h) (n*h) where
  Idx := F.Idx × G.Idx
  dirs := F.dirs ×ˢ G.dirs
  hits P Q := F.hits P Q ×ˢ G.hits P Q
  sub P Q := product_subset_product (F.sub P Q) (G.sub P Q)
  joined P Q R t u v := by
    obtain ⟨uf,ug⟩ := mem_product.mp u
    obtain ⟨vf,vg⟩ := mem_product.mp v
    simp only [Nat.cast_mul]
    exact (F.joined P Q R _ uf vf).glue (G.joined P Q R _ ug vg)
      (Nat.isCoprime_iff_coprime.mpr hc) dvd_rfl (by exact_mod_cast hm) dvd_rfl dvd_rfl

lemma Frame.cross_w (F : Frame m n) (G : Frame h h)
    (hc : m.Coprime h) (hm : n ∣ m) (P Q : Pt) :
    (F.cross G hc hm).w P Q = F.w P Q * G.w P Q := by
  simp only [Frame.w,Frame.cross,card_product,Nat.cast_mul]

/-- Each index of the row list represents a divisor and contributes one
nonnegative coefficient to a lower bound for pair multiplicity. -/
structure Bundle (n : ℕ) where
  F : Frame n n
  Idx : Type
  rows : Finset Idx
  rad : Idx → ℕ
  coeff : Idx → ℝ
  count : rows.card ≤ n.divisors.card
  div : ∀ i ∈ rows, rad i ∣ n
  pos : ∀ i ∈ rows, 0 < rad i
  nonneg : ∀ i ∈ rows, 0 ≤ coeff i
  le : ∀ i ∈ rows, coeff i ≤ rad i
  many : n ≤ F.dirs.card
  mass : (F.dirs.card:ℝ) = n * ∑ i ∈ rows, coeff i / (rad i:ℝ)^2
  lower : ∀ P Q : Pt,
    (∑ i ∈ rows, if Agree (rad i) P Q then coeff i else 0) ≤ F.w P Q

end
end TorusCount
