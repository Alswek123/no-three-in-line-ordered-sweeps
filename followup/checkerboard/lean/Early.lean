import Later

/-! A short chain of individually checked starting points. -/
namespace Prellberg
open Board Board.Force
noncomputable section
variable {u : Profile} {r : Root}

def spot (n : ℕ) (k i : ℤ) : Prop :=
  let X := n*(1.5768233968738085:ℝ)-k
  let Y := n*(1.3228042594029821:ℝ)-i
  let Z := n*(1.3228042594029822:ℝ)-i
  1 ≤ n ∧ 0 ≤ n*(1.5768233968738084:ℝ)-k ∧ 0 ≤ Y ∧
  Good (0.148083*Y-1.96314*X) (0.148084*Z-1.96313*X) (0.79642*X+4/(3*n))

theorem force_spot (a : u.Exact r) {n : ℕ} {k i : ℤ} (h : spot n k i) :
    Forced (alpha r) n := by
  obtain ⟨lo,hi,gl,gu⟩ := a.frequencies
  obtain ⟨hn,p,b,g⟩ := h
  have pos : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  exact force_box a hn (k:=k) (i:=i)
    (p.trans (sub_le_sub (mul_le_mul_of_nonneg_left lo pos) le_rfl))
    (sub_le_sub (mul_le_mul_of_nonneg_left hi pos) le_rfl) b
    (sub_le_sub (mul_le_mul_of_nonneg_left gl pos) le_rfl)
    (sub_le_sub (mul_le_mul_of_nonneg_left gu pos) le_rfl) le_rfl g

theorem precede {x : ℝ} (f : ℕ) (m : ℕ) (z : f ≤ m+1933) (h : Forced x f)
    (w : ∀ N : ℕ, f < N → Window x N) :
    ∀ N : ℕ, m < N → Window x N := by
  intro N lo
  rcases le_or_gt N f with b|b
  · exact ⟨f,b,by omega,h⟩
  exact w N b

theorem spot1907 : spot 1907 3007 2522 := by
  norm_num [spot,Good,long,short]

theorem spot3840 : spot 3840 6055 5079 := by
  norm_num [spot,Good,long,short]

theorem spot5773 : spot 5773 9103 7636 := by
  norm_num [spot,Good,long,short]

theorem spot7706 : spot 7706 12151 10193 := by
  norm_num [spot,Good,long,short]

theorem spot9639 : spot 9639 15199 12750 := by
  norm_num [spot,Good,long,short]

theorem spot11572 : spot 11572 18247 15307 := by
  norm_num [spot,Good,long,short]

theorem spot13108 : spot 13108 20669 17339 := by
  norm_num [spot,Good,long,short]

theorem spot15041 : spot 15041 23717 19896 := by
  norm_num [spot,Good,long,short]

theorem spot16974 : spot 16974 26765 22453 := by
  norm_num [spot,Good,long,short]

theorem spot17742 : spot 17742 27976 23469 := by
  norm_num [spot,Good,long,short]

theorem spot19675 : spot 19675 31024 26026 := by
  norm_num [spot,Good,long,short]

theorem spot20443 : spot 20443 32235 27042 := by
  norm_num [spot,Good,long,short]

theorem spot22376 : spot 22376 35283 29599 := by
  norm_num [spot,Good,long,short]

theorem spot24283 : spot 24283 38290 32121 := by
  norm_num [spot,Good,long,short]

theorem spot26216 : spot 26216 41338 34678 := by
  norm_num [spot,Good,long,short]

theorem spot28149 : spot 28149 44386 37235 := by
  norm_num [spot,Good,long,short]

theorem spot30082 : spot 30082 47434 39792 := by
  norm_num [spot,Good,long,short]

theorem spot32015 : spot 32015 50482 42349 := by
  norm_num [spot,Good,long,short]

theorem spot33948 : spot 33948 53530 44906 := by
  norm_num [spot,Good,long,short]

theorem spot35881 : spot 35881 56578 47463 := by
  norm_num [spot,Good,long,short]

theorem spot37417 : spot 37417 59000 49495 := by
  norm_num [spot,Good,long,short]

theorem spot39350 : spot 39350 62048 52052 := by
  norm_num [spot,Good,long,short]

theorem spot41283 : spot 41283 65096 54609 := by
  norm_num [spot,Good,long,short]

theorem spot42819 : spot 42819 67518 56641 := by
  norm_num [spot,Good,long,short]

theorem spot44752 : spot 44752 70566 59198 := by
  norm_num [spot,Good,long,short]

theorem spot46685 : spot 46685 73614 61755 := by
  norm_num [spot,Good,long,short]

theorem spot48592 : spot 48592 76621 64277 := by
  norm_num [spot,Good,long,short]

theorem spot50525 : spot 50525 79669 66834 := by
  norm_num [spot,Good,long,short]

theorem all_windows (a : u.Exact r) :
    ∀ N : ℕ, 0 < N → Window (alpha r) N := by
  apply precede 1907 0 (by decide) (force_spot a spot1907)
  apply precede 3840 1907 (by decide) (force_spot a spot3840)
  apply precede 5773 3840 (by decide) (force_spot a spot5773)
  apply precede 7706 5773 (by decide) (force_spot a spot7706)
  apply precede 9639 7706 (by decide) (force_spot a spot9639)
  apply precede 11572 9639 (by decide) (force_spot a spot11572)
  apply precede 13108 11572 (by decide) (force_spot a spot13108)
  apply precede 15041 13108 (by decide) (force_spot a spot15041)
  apply precede 16974 15041 (by decide) (force_spot a spot16974)
  apply precede 17742 16974 (by decide) (force_spot a spot17742)
  apply precede 19675 17742 (by decide) (force_spot a spot19675)
  apply precede 20443 19675 (by decide) (force_spot a spot20443)
  apply precede 22376 20443 (by decide) (force_spot a spot22376)
  apply precede 24283 22376 (by decide) (force_spot a spot24283)
  apply precede 26216 24283 (by decide) (force_spot a spot26216)
  apply precede 28149 26216 (by decide) (force_spot a spot28149)
  apply precede 30082 28149 (by decide) (force_spot a spot30082)
  apply precede 32015 30082 (by decide) (force_spot a spot32015)
  apply precede 33948 32015 (by decide) (force_spot a spot33948)
  apply precede 35881 33948 (by decide) (force_spot a spot35881)
  apply precede 37417 35881 (by decide) (force_spot a spot37417)
  apply precede 39350 37417 (by decide) (force_spot a spot39350)
  apply precede 41283 39350 (by decide) (force_spot a spot41283)
  apply precede 42819 41283 (by decide) (force_spot a spot42819)
  apply precede 44752 42819 (by decide) (force_spot a spot44752)
  apply precede 46685 44752 (by decide) (force_spot a spot46685)
  apply precede 48592 46685 (by decide) (force_spot a spot48592)
  apply precede 50525 48592 (by decide) (force_spot a spot50525)
  intro N h
  exact later a (by omega)

end
end Prellberg
