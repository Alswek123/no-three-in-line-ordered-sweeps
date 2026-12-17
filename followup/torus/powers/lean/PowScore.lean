import PowThreshold
/-!
A period of the maximum is defined directly using its value for
arbitrary positive integer lengths. No period theorem is assumed.
-/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


variable {n u c : ℤ} {v w : ℕ}

def Score (p a : ℕ) (n : ℤ) (v : ℕ) : Prop :=
  ∃ S, Valid n (z p a) S ∧ NoThree n (z p a) S ∧ v ≤ S.card

def Maximum (p a : ℕ) (n : ℤ) (v : ℕ) : Prop :=
  (∀ S, Valid n (z p a) S → NoThree n (z p a) S → S.card ≤ v) ∧
  (∃ S, Valid n (z p a) S ∧ NoThree n (z p a) S ∧ S.card = v)

def Period (p a : ℕ) (d : ℤ) : Prop :=
  0 < d ∧ ∀ n : ℤ, 0 < n → ∀ v, Maximum p a n v ↔ Maximum p a (n+d) v

lemma scores (p a : ℕ) (n : ℤ) (v : ℕ) :
    Maximum p a n v ↔ ∀ w, Score p a n w ↔ w ≤ v := by
  constructor
  · rintro ⟨ub,S,hv,hc,he⟩ w
    exact ⟨by
      rintro ⟨T,hu,ht,ht'⟩
      exact ht'.trans (ub T hu ht),fun e => ⟨S,hv,hc,e.trans he.ge⟩⟩
  · intro h
    have ub (T : Board) (hv : Valid n (z p a) T) (hc : NoThree n (z p a) T) :
        T.card ≤ v := (h _).mp ⟨T,hv,hc,le_rfl⟩
    obtain ⟨S,hs,hc,he⟩ := (h v).mpr le_rfl
    exact ⟨ub,S,hs,hc,le_antisymm (ub S hs hc) he⟩

lemma score_bound (h : Score p a n v) : v ≤ 2*p^a := by
  obtain ⟨S,hv,hc,he⟩ := h
  have hh := cap_iff.mpr hc
  have hs : Set.MapsTo Prod.snd (S : Set Pt) (box p a : Set ℤ) :=
    fun P hP => mem_Ico.mpr (hv P hP).2.2
  have bound : ∀ t ∈ box p a, (S.filter (fun P => P.2=t)).card ≤ 2 := by
    intro t _
    apply (hh.sub (filter_subset _ _)).bound
    intro P hP Q hQ R hR
    have hp := (mem_filter.mp hP).2
    have hq := (mem_filter.mp hQ).2
    have hr := (mem_filter.mp hR).2
    exact ⟨1,0,⟨Q.1-P.1,by simp [Int.ModEq],by simp [hq,hp,Int.ModEq]⟩,
      R.1-P.1,by simp [Int.ModEq],by simp [hr,hp,Int.ModEq]⟩
  apply he.trans
  rw [card_eq_sum_card_fiberwise hs]
  exact (sum_le_sum bound).trans (by rw [sum_const,smul_eq_mul,count_box,mul_comm])

lemma full_score : Full p a b ↔ Score p a (z p b) (2*p^a) := by
  constructor
  · rintro ⟨S,hv,hc,he⟩
    exact ⟨S,hv,hc,he.ge⟩
  · rintro ⟨S,hv,hc,he⟩
    have e : Score p a (z p b) S.card := ⟨S,hv,hc,le_rfl⟩
    exact ⟨S,hv,hc,le_antisymm (score_bound e) he⟩

lemma score_lift (hn : 0 < n) (hu : u ∣ n) (h : Score p a u v) : Score p a n v := by
  obtain ⟨S,hv,hc,he⟩ := h
  refine ⟨S,?_,cap_iff.mp ?_,he⟩
  · intro x hx
    have h1 := hv x hx
    exact ⟨h1.1,h1.2.1.trans_le (Int.le_of_dvd hn hu),h1.2.2⟩
  · intro P hP Q hQ R hR i j l e
    exact cap_iff.mpr hc P hP Q hQ R hR i j l (e.reduce hu dvd_rfl)

lemma two_score (hp : p.Prime) (ha : 0 < a) (hn : 0 < n)
    (hv : v ≤ 2) : Score p a n v := by
  let A : Board := {(0,0),(0,1)}
  have e : A.card = 2 := by decide
  refine ⟨A,?_,cap_iff.mp ?_,hv.trans e.ge⟩
  · have h1 : 1 < z p a := one_lt_pow₀ (by exact_mod_cast hp.one_lt) ha.ne'
    intro P hP
    simp only [A,mem_insert,mem_singleton] at hP
    rcases hP with rfl|rfl <;> simp only <;> omega
  · intro P hP Q hQ R hR pq pr qr _
    have := two_lt_card_iff.mpr ⟨P,Q,R,hP,hQ,hR,pq,pr,qr⟩
    omega

end TorusPower
