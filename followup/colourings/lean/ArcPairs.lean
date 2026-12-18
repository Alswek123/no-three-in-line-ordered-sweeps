import Mathlib.Tactic.Zify
import ArcColumn
import ArcRiskSum

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {n : ℕ}

def Before (i j : Site n) : Prop :=
  i.1.val < j.1.val ∨ (i.1.val = j.1.val ∧ i.2.val < j.2.val)

def past (v : Site n) : Finset (Site n × Site n) :=
  univ.filter fun p => Before p.1 p.2 ∧ Before p.2 v ∧ area p.1 p.2 v = 0

def distX (v i : Site n) : ℕ := v.1.val - i.1.val

def layer (v : Site n) (a b : ℕ) :=
  ((past v).filter (fun p => distX v p.1 = a)).filter (fun p => distX v p.2 = b)

theorem past_iff {i j v : Site n} :
    (i,j) ∈ past v ↔ Before i j ∧ Before j v ∧ area i j v = 0 := by
  simp [past]

theorem layer_iff {i j v : Site n} {a b : ℕ} :
    (i,j) ∈ layer v a b ↔ ((i,j) ∈ past v ∧ distX v i = a) ∧ distX v j = b := by
  simp [layer]

lemma past_shape {i j v : Site n} (h : (i,j) ∈ past v) :
    (i.1.val = v.1.val ∧ j.1.val = v.1.val) ∨
    (i.1.val < j.1.val ∧ j.1.val < v.1.val) := by
  obtain ⟨ij,jv,e⟩ := past_iff.mp h
  unfold area at e
  rcases ij with hij|⟨hij,yi⟩ <;> rcases jv with hjv|⟨hjv,yj⟩
  · exact Or.inr ⟨hij,hjv⟩
  · have xp : (0:ℤ) < (j.1.val:ℤ) - i.1.val := by omega
    have yp : (0:ℤ) < (v.2.val:ℤ) - j.2.val := by omega
    rw [←hjv] at e
    nlinarith only [mul_pos xp yp,e]
  · have xp : (0:ℤ) < (v.1.val:ℤ) - i.1.val := by omega
    have yp : (0:ℤ) < (j.2.val:ℤ) - i.2.val := by omega
    rw [←hij] at e
    nlinarith only [mul_pos yp xp,e]
  · exact Or.inl ⟨hij.trans hjv,hjv⟩

lemma past_gaps {i j v : Site n} (h : (i,j) ∈ past v) :
    (distX v i = 0 ∧ distX v j = 0) ∨
      (distX v i ∈ Icc 1 v.1.val ∧ distX v j ∈ Ico 1 (distX v i)) := by
  have t := past_shape h
  simp only [distX,mem_Icc,mem_Ico]
  omega

lemma past_equation {i j v : Site n} (h : (i,j) ∈ past v) :
    align v.2.val (distX v i) (distX v j) i.2.val j.2.val := by
  have s := past_shape h
  have a : i.1.val ≤ v.1.val := by omega
  have b : j.1.val ≤ v.1.val := by omega
  have e := (past_iff.mp h).2.2
  unfold area at e
  unfold align distX
  zify [a,b]
  linarith only [e]

theorem layer_card (v : Site n) (a b : ℕ) :
    (layer v a b).card ≤ (choices n v.2.val a b).card := by
  apply card_le_card_of_injOn (fun p => (p.1.2,p.2.2))
  · rintro ⟨i,j⟩ h
    obtain ⟨⟨t,rfl⟩,rfl⟩ := layer_iff.mp h
    exact choices_iff.mpr (past_equation t)
  · rintro ⟨i,j⟩ h ⟨k,l⟩ g eq
    obtain ⟨⟨u,ai⟩,bj⟩ := layer_iff.mp h
    obtain ⟨⟨w,ak⟩,bl⟩ := layer_iff.mp g
    have a' := past_shape u
    have b' := past_shape w
    unfold distX at ai bj ak bl
    change (i.2,j.2) = (k.2,l.2) at eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    have ex : i.1.val = k.1.val := by omega
    have ey : j.1.val = l.1.val := by omega
    exact Prod.ext (Prod.ext (Fin.ext ex) e₁) (Prod.ext (Fin.ext ey) e₂)

lemma vertical_card (v : Site n) : (layer v 0 0).card ≤ n*n := by
  have le := (layer_card v 0 0).trans (card_le_univ _)
  simpa using le

end
end ArcColour
