import CutLoad

namespace CutBoard

set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

abbrev Masks := ℕ × ℕ × ℕ × ℕ

def selectMask (s : Masks) (r : ℕ) : ℕ :=
  match r with
  | 0 => s.1
  | 1 => s.2.1
  | 2 => s.2.2.1
  | _ => s.2.2.2

def enlarge (s : Masks) (j c r : ℕ) : ℕ :=
  selectMask s r |||
    if decide (r < c) || (selectMask s (r-c)).testBit j then 2^j else 0

def packed (w f : Point → ℕ) : List Point → Masks
  | [] => (0,0,0,0)
  | a :: l =>
      let g := enlarge (packed w f l) (f a) (w a)
      (g 0,g 1,g 2,g 3)

theorem unpack (w f : Point → ℕ) (l : List Point) (r : ℕ) (hr : r ≤ 3) :
    selectMask (packed w f l) r = excess w f l r := by
  induction l generalizing r with
  | nil =>
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  | cons a l ih =>
    have he : selectMask (packed w f (a :: l)) r =
        enlarge (packed w f l) (f a) (w a) r := by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> rfl
    rw [he, enlarge, ih r hr, ih (r-w a) (by omega), excess]

def passes (w : Point → ℕ) : List Point → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, m :: ms =>
    decide (a.2 ≤ 485) && l.all (fun b => decide (code a < code b)) &&
      decide (1 ≤ w a ∧ w a ≤ 2) &&
      (selectMask (packed w (key a m) l) (4-w a) == 0) && passes w l ms

theorem passes_ok (w : Point → ℕ) (l : List Point) (ms : List ℕ) (h : passes w l ms = true) :
    checkMass w l ms = true := by
  induction l generalizing ms with
  | nil => simp [checkMass]
  | cons a l ih =>
    cases ms with
    | nil => simp [passes] at h
    | cons m ms =>
      simp only [passes, Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨⟨⟨hx,⟨hw,hh⟩⟩,he⟩,hf⟩ := h
      rw [unpack _ _ _ _ (by omega)] at he
      simp only [checkMass, Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
      exact ⟨⟨⟨hx,hh⟩,he⟩,ih ms hf⟩

end CutBoard
