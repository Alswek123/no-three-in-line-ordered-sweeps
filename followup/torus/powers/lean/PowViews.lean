import PowBasic
/-!
For any base point, a fixed line can serve at most one other point.
A first family of slopes will force two classes in a full configuration.
-/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}

def View (p a b d : ℕ) (P Q : Pt) : Prop :=
  ∃ t ∈ box p a, On (z p b) (z p a) P (z p d) t Q

lemma view_bound (h : Cap (z p b) (z p a) S) (hp : P ∈ S)
    (hs : T ⊆ S) (hn : P ∉ T)
    (hv : ∀ Q ∈ T, View p a b d P Q) : T.card ≤ p^a := by
  classical
  let f : Pt → ℤ := fun Q => if e : Q ∈ T then Classical.choose (hv Q e) else 0
  have he (Q : Pt) (hq : Q ∈ T) :
      f Q ∈ box p a ∧ On (z p b) (z p a) P (z p d) (f Q) Q := by
    simp only [f,dif_pos hq]
    exact Classical.choose_spec (hv Q hq)
  rw [← count_box]
  apply Finset.card_le_card_of_injOn f (fun Q hq => (he Q hq).1)
  intro Q hq R hr eq
  by_contra ne
  have eu : P ≠ Q := fun e => hn (e.symm ▸ (show Q ∈ T from hq))
  have ev : P ≠ R := fun e => hn (e.symm ▸ (show R ∈ T from hr))
  exact h P hp Q (hs hq) R (hs hr) eu ev ne
    ⟨z p d,f Q,(he Q hq).2,eq.symm ▸ (he R hr).2⟩

lemma view_of_unit (hp : p.Prime) (dx : z p d ∣ Q.1-P.1)
    (hn : ¬ z p (d+1) ∣ Q.1-P.1) : View p a b d P Q := by
  obtain ⟨u,hu,he⟩ := exact_factor dx hn
  obtain ⟨t,ht,h⟩ := invert hp he a (Q.2-P.2)
  exact ⟨t,ht,u,hu.symm ▸ Int.ModEq.refl _,h⟩

lemma view_same_row (hp : p.Prime) (dx : z p d ∣ Q.1-P.1) (hy : Q.2=P.2) :
    View p a b d P Q := by
  obtain ⟨u,hu⟩ := dx
  exact ⟨0,mem_Ico.mpr ⟨le_rfl,pos hp a⟩,u,by rw [hu],by simp [hy,Int.ModEq]⟩

lemma view_transfer (hp : p.Prime) (dx : z p d ∣ Q.1-P.1)
    (hy : z p j ∣ Q.2-P.2) (hn : ¬ z p (d+j+1) ∣ Q.1-P.1) : View p a b d P Q := by
  obtain ⟨x,hx⟩ := dx
  obtain ⟨y,hy'⟩ := hy
  have hnx : ¬ z p (j+1) ∣ x := by
    intro e
    apply hn
    rw [hx,Nat.add_assoc,prod]
    exact mul_dvd_mul_left _ e
  obtain ⟨i,hi,hd,he⟩ := split_order hnx
  obtain ⟨u,hu,hp'⟩ := exact_factor hd he
  obtain ⟨v,hv⟩ := z_dvd p (show i ≤ j by omega)
  obtain ⟨t,ht,eq⟩ := invert hp hp' a (v*y)
  refine ⟨t,ht,x,by rw [hx],?_⟩
  convert eq.mul_left (z p i) using 1
  · rw [hu]; ring
  · rw [hy',hv]; ring

lemma not_all (hp : p.Prime) (ha : 0 < a) (h : Cap (z p b) (z p a) S)
    (hc : S.card = 2*p^a) (P : Pt) :
    ¬ ∀ Q ∈ S, z p b ∣ Q.1-P.1 := by
  intro H
  have eq : S.card ≤ 2 := by
    apply h.bound
    intro A ha' B hb C hc'
    have aux (V : Pt) (hv : V ∈ S) : On (z p b) (z p a) A 0 1 V := by
      refine ⟨V.2-A.2,Int.modEq_iff_dvd.mpr ?_,by simp [Int.ModEq]⟩
      simpa only [zero_mul,sub_zero,sub_sub_sub_cancel_right] using dvd_sub (H V hv) (H A ha')
    exact ⟨0,1,aux B hb,aux C hc'⟩
  have lt : 1 < p^a := one_lt_pow₀ hp.one_lt ha.ne'
  omega

lemma common_prefix (hp : p.Prime) (ha : 0 < a) (h : Cap (z p b) (z p a) S)
    (hc : S.card = 2*p^a) (P : Pt) :
    ∃ d, (∀ Q ∈ S, z p d ∣ Q.1-P.1) ∧ ∃ R ∈ S, ¬ z p (d+1) ∣ R.1-P.1 := by
  classical
  let F : ℕ → Prop := fun i => ∀ Q ∈ S, z p i ∣ Q.1-P.1
  let d := Nat.findGreatest F b
  have hd : d ≤ b := Nat.findGreatest_le _
  have he : F d := Nat.findGreatest_spec (Nat.zero_le b) (show F 0 by simp [F,z])
  have hne : d ≠ b := by
    intro e
    rw [e] at he
    exact not_all hp ha h hc P he
  refine ⟨d,he,?_⟩
  have hn : ¬ F (d+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self d) (by omega)
  unfold F at hn
  push_neg at hn
  exact hn

end TorusPower
