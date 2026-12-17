import PowDouble
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! Witness, cardinality and the primitive-line formulation. -/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


def rep (p a b : ℕ) (u : Pt) : Pt := ((raw p a u).1%z p b,u.2)

lemma rep_inj (hp : p.Prime) (hb : 0 < b) :
    Set.InjOn (rep p a b) ↑(domain p a) := by
  intro P hP Q hQ e
  have he : (raw p a P).1 ≡ (raw p a Q).1 [ZMOD z p b] := congrArg Prod.fst e
  exact Prod.ext (match_bit hp hP hQ (Int.modEq_iff_dvd.mp (he.of_dvd (p_dvd _ hb))))
    (show (rep p a b P).2 = (rep p a b Q).2 from congrArg Prod.snd e)

lemma rep_cap (hp : p.Prime) (hb : width p a ≤ b) :
    Cap (z p b) (z p a) ((domain p a).image (rep p a b)) := by
  intro A hA B hB C hC pq pr qr h
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hA
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hB
  obtain ⟨R,hR,rfl⟩ := mem_image.mp hC
  apply double_cap hp hP hQ hR (fun e => pq (congrArg _ e)) (fun e => pr (congrArg _ e))
    (fun e => qr (congrArg _ e))
  have hr : Line (z p b) (z p a) (raw p a P) (raw p a Q) (raw p a R) :=
    line_shift h (zmod _ _) (Int.ModEq.refl _) (zmod _ _) (Int.ModEq.refl _)
      (zmod _ _) (Int.ModEq.refl _)
  exact hr.reduce (z_dvd p hb) dvd_rfl

def Full (p a b : ℕ) : Prop :=
  ∃ S, Valid (z p b) (z p a) S ∧ NoThree (z p b) (z p a) S ∧ S.card = 2*p^a

theorem fill (hp : p.Prime) (ha : 0 < a) (hb : width p a ≤ b) :
    Full p a b := by
  refine ⟨(domain p a).image (rep p a b),?_,cap_iff.mp (rep_cap hp hb),?_⟩
  · intro Q hq
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hq
    refine ⟨Int.emod_nonneg _ (pos hp _).ne',Int.emod_lt_of_pos _ (pos hp _),?_⟩
    exact mem_Ico.mp (mem_product.mp hP).2
  · have e := lt_of_lt_of_le ha (le_trans (width_le p a) hb)
    rw [card_image_of_injOn (rep_inj hp e),domain,card_product,count_box]
    rfl

lemma limit_second (h : Cap (z p b) (z p a) S)
    (hv : Valid (z p b) (z p a) S) : S.card ≤ 2*p^a := by
  have hs : Set.MapsTo Prod.snd (S : Set Pt) (box p a : Set ℤ) :=
    fun P hP => mem_Ico.mpr (hv P hP).2.2
  have bound : ∀ t ∈ box p a, (S.filter (fun P => P.2=t)).card ≤ 2 := by
    intro t _
    apply (h.sub (filter_subset _ _)).bound
    intro P hP Q hQ R hR
    have hp := (mem_filter.mp hP).2
    have hq := (mem_filter.mp hQ).2
    have hr := (mem_filter.mp hR).2
    exact ⟨1,0,⟨Q.1-P.1,by simp [Int.ModEq],by simp [hq,hp,Int.ModEq]⟩,
      R.1-P.1,by simp [Int.ModEq],by simp [hr,hp,Int.ModEq]⟩
  rw [card_eq_sum_card_fiberwise hs]
  exact (sum_le_sum bound).trans (by rw [sum_const,smul_eq_mul,count_box,mul_comm])

lemma limit_first (h : Cap (z p b) (z p a) S)
    (hv : Valid (z p b) (z p a) S) : S.card ≤ 2*p^b := by
  have hs : Set.MapsTo Prod.fst (S : Set Pt) (box p b : Set ℤ) :=
    fun P hP => mem_Ico.mpr ⟨(hv P hP).1,(hv P hP).2.1⟩
  have bound : ∀ t ∈ box p b, (S.filter (fun P => P.1=t)).card ≤ 2 := by
    intro t _
    apply (h.sub (filter_subset _ _)).bound
    intro P hP Q hQ R hR
    have hp := (mem_filter.mp hP).2
    have hq := (mem_filter.mp hQ).2
    have hr := (mem_filter.mp hR).2
    exact ⟨0,1,⟨Q.2-P.2,by simp [hq,hp,Int.ModEq],by simp [Int.ModEq]⟩,
      R.2-P.2,by simp [hr,hp,Int.ModEq],by simp [Int.ModEq]⟩
  rw [card_eq_sum_card_fiberwise hs]
  exact (sum_le_sum bound).trans (by rw [sum_const,smul_eq_mul,count_box,mul_comm])

lemma Full.le (hp : p.Prime) (h : Full p a b) : a ≤ b := by
  obtain ⟨S,hv,hc,he⟩ := h
  have := limit_first (cap_iff.mpr hc) hv
  by_contra! h'
  have hlt := pow_lt_pow_right₀ hp.one_lt h'
  omega

end TorusPower
