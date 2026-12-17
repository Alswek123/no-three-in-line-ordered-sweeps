import SplitKeep
import SplitShape

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! Quantitative separation is one choice of the interval lists. -/

def around (x r : ℝ) : Strip := (x-r,2*r)
def two (x y r : ℝ) : ListOfStrips := {around x r,around y r}

theorem two_ok (x y r : ℝ) (hr : 0 ≤ r) : Small 2 (8*r) (two x y r) := by
  have c : (two x y r).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have h : ∀ B ∈ two x y r, B.2 = 2*r := by
    intro B hb
    simp only [two, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl <;> rfl
  have e : ((two x y r).card : ℝ) ≤ 2 := by exact_mod_cast c
  refine ⟨fun B hb => by rw [h B hb]; positivity,e,?_⟩
  have a := sum_le_card_nsmul (two x y r) (fun B => B.2) (2*r) (fun B hb => (h B hb).le)
  rw [nsmul_eq_mul] at a
  nlinarith

theorem two_avoid {x y z r : ℝ} (miss : ¬ hit (two x y r) z) :
    r < |z-x| ∧ r < |z-y| := by
  constructor
  · by_contra! e
    obtain ⟨l,u⟩ := abs_le.mp e
    apply miss
    exact ⟨around x r,by simp [two],by unfold around inside; dsimp only; constructor <;> linarith⟩
  · by_contra! e
    obtain ⟨l,u⟩ := abs_le.mp e
    apply miss
    exact ⟨around y r,by simp [two],by unfold around inside; dsimp only; constructor <;> linarith⟩

def radius (n L j : ℕ) : ℝ := if j = 0 then 1/((n:ℝ)*L^3) else 1/(L:ℝ)^3

def otherValue (u : Tail) := value (u.2.1+1,u.2.2+1)
def ownWin (L : ℕ) : Menu := fun _ u => two (otherValue u) (otherValue u) (1/(L:ℝ)^2)

variable {n B L : ℕ} (E : Encoding n B L) (other : Board → ℝ)

def pairWin (j : ℕ) (T : Board) : Menu :=
  fun _ _ => two (value (E.fr T)) (other T) (radius n L j)

def Spaced (V : Board) : Prop :=
  ∀ T ∈ E.triples, T ⊆ V →
    (∀ x ∈ T, 1/(L:ℝ)^2 < |value (E.fr T)-otherValue (E.aux x T)|) ∧
    (∀ U ∈ E.triples, U ⊆ V → T ≠ U →
      radius n L (T ∩ U).card < |value (E.fr T)-value (E.fr U)| ∧
      radius n L (T ∩ U).card < |value (E.fr T)-other U|)

theorem no_hit {T A : Board} {F : Menu} {x : Site}
    (te : T ∈ E.triples) (miss : T ∉ zone E A F)
    (hx : x ∈ T) (ha : x ∈ A) : ¬ hit (F x (E.aux x T)) (value (E.fr T)) :=
  fun hw => miss (mem_biUnion.mpr ⟨x,ha,mem_filter.mpr ⟨te,hx,hw⟩⟩)

theorem spacing {V : Board} (lin : LinearOn E V)
    (ha : Avoid E (ownWin L) (pairWin E other 1) (pairWin E other 0) V) :
    Spaced E other V := by
  intro T te tv
  obtain ⟨hg,ht⟩ := E.shape T te
  obtain ⟨own,all⟩ := ha T te tv
  constructor
  · intro x hx
    exact (two_avoid (no_hit E te own hx (hg hx))).1
  intro U ue uv ne
  obtain ⟨meet,disj⟩ := all U ue uv ne
  have small := lin T te U ue tv uv ne
  by_cases h : (T ∩ U).card = 0
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    rw [h]
    exact two_avoid (no_hit E te (disj h) hx (hg hx))
  have e : (T ∩ U).card = 1 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T ∩ U).card by omega)
  obtain ⟨xt,xu⟩ := mem_inter.mp hx
  rw [e]
  exact two_avoid (no_hit E te (meet e) xt xu)

theorem finite_spacing {C : ℝ} {W : Catalog} {μ : Board → ℝ}
    (bp : 0 < B) (hn : 0 < n) (hl : 0 < L)
    (hc : 0 ≤ C) (hc₀ : 2*(n:ℝ)*L^3 ≤ (B:ℝ)^2)
    (mass : ∑ S ∈ W, μ S = 1) (pos : ∀ S ∈ W, 0 ≤ μ S)
    (lines : ∀ S ∈ W, LinearOn E S)
    (h₃ : Budget W μ 3 (C/(n:ℝ)^3))
    (h₅ : Budget W μ 5 (C/(n:ℝ)^5))
    (h₆ : Budget W μ 6 (C/(n:ℝ)^6)) :
    ∃ S ∈ W, ∃ V ⊆ S, Spaced E other V ∧
      (∑ U ∈ W, μ U*U.card) - loss n L C ≤ V.card := by
  have o : Light 2 (near L) (ownWin L) := by
    intro x a
    rw [near,show (8:ℝ)/L^2 = 8*(1/L^2) by ring]
    exact two_ok _ _ _ (by positivity)
  have p : ∀ U ∈ E.triples, Light 2 (joint L) (pairWin E other 1 U) := by
    intro U _ x a
    rw [joint,show (8:ℝ)/L^3 = 8*(1/L^3) by ring]
    exact two_ok _ _ _ (by positivity)
  have q : ∀ U ∈ E.triples, Light 2 (far n L) (pairWin E other 0 U) := by
    intro U _ x a
    rw [far,show (8:ℝ)/(n*L^3) = 8*(1/(n*L^3)) by ring]
    exact two_ok _ _ _ (by positivity)
  obtain ⟨S,hs,V,hv,ok,size⟩ := finite_avoidance E bp hn hl
    (by norm_num : (0:ℝ) ≤ 2) hc hc₀ o p q mass pos h₃ h₅ h₆
  have fl : LinearOn E V := fun T ht U hu tv uv ne =>
    lines S hs T ht U hu (tv.trans hv) (uv.trans hv) ne
  exact ⟨S,hs,V,hv,spacing E other fl ok,size⟩

end Layers
end Reveal
