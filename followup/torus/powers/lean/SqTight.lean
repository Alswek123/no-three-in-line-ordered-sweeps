import SqFar
/-! An odd graph misses a near direction. The slack is a multiple of p,
so all terminal directions at that point must occur. -/
namespace TorusPower
open TorusSix Finset
namespace Square
variable {p : ℕ} {P Q R A B : Pt} {S T : Board} {s t : ℤ}


lemma near_dvd (h : Scheme p S) (P : Pt) : p ∣ near_count p S P := by
  have he : p ∣ (S \ groupX S p P).card := by
    have h0 := Nat.dvd_sub (show p ∣ S.card by rw [h.size]; exact dvd_pow_self _ (by decide))
      (h.gsize P)
    have eq := card_sdiff_add_card_eq_card (gsub (p:=p) (S:=S) (P:=P))
    rw [← eq,Nat.add_sub_cancel] at h0
    exact h0
  exact dvd_add he (dvd_mul_right _ _)

lemma tight_exists (h : Scheme p S) : ∃ P ∈ S, Tight p S P := by
  obtain ⟨P,hP,hn⟩ := h.miss
  have hd := h.prime.two_le
  have h1 : (1:ℤ) ∈ units p 2 := by
    apply mem_units.mpr
    constructor
    · exact mem_Ico.mpr ⟨by decide,one_lt_pow₀
        (by exact_mod_cast h.prime.one_lt) (by decide)⟩
    · exact fun e => h.prime.not_dvd_one (Int.natCast_dvd.mp e)
  have hu : near_count p S P < (units p 2).card := by
    by_contra! e
    obtain ⟨Q,hQ,pq,v⟩ := (h.near hP).2 e 1 h1
    exact hn Q hQ pq v
  rw [count_units h.prime (by decide),show 2-1=1 by decide,pow_one] at hu
  have h2 := Nat.dvd_sub (dvd_mul_left p (p-1)) (near_dvd h P)
  have he := Nat.le_of_dvd (Nat.sub_pos_of_lt hu) h2
  have heq : (p-1)*p+p = p^2 := by
    rw [sq,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have a := near_formula h P
  have b := far_formula h hP
  exact ⟨P,hP,by unfold Tight;omega⟩

lemma interior (h : Scheme p S) (hP : P ∈ S) (ht : Tight p S P) :
    ∃ Q ∈ cell S p P, P ≠ Q := by
  have sub := card_le_card (gsub (S:=S) (p:=p) (P:=P))
  rw [h.size] at sub
  by_contra! he
  have hs : cell S p P ⊆ {P} := fun x hx => mem_singleton.mpr (he x hx).symm
  have hc := card_le_card hs
  rw [card_singleton] at hc
  have hq := Nat.mul_le_mul_left p hc
  rw [mul_one] at hq
  have hf := far_formula h hP
  have hp := h.prime.pos
  unfold Tight at ht
  omega

lemma exterior (h : Scheme p S) (hP : P ∈ S) (ht : Tight p S P) :
    ∃ R ∈ groupX S p P, R ∉ band S p P := by
  have hs := card_le_card (csub (S:=S) (p:=p) (P:=P))
  rw [h.bsize] at hs
  by_contra! he
  have hc := card_le_card (show groupX S p P ⊆ band S p P from fun x hx => he x hx)
  rw [h.bsize] at hc
  have hq := Nat.mul_le_mul_left p hs
  rw [← sq] at hq
  have hf := far_formula h hP
  have hp := h.prime.pos
  unfold Tight at ht
  omega

end Square
end TorusPower
