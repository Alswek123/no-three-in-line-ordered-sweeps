import CubeLocal

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

theorem peak_simple (h : Large S) (ha : Peak S a) : Simple S a := by
  intro p hp q hq m
  by_contra! ne
  obtain ⟨pS,rfl⟩ := in_box.mp hp
  have g := dbl (sub_here pS) (show q ∈ subcell S p from in_box.mpr ⟨hq,m.symm⟩) ne
  have s := sub_two h.cap h.big pS
  have each (d : J) : 2*(rest S d (base p)).card + 3*(cluster S d p).card +
      12*(deep S d p).card ≤ 30 := by
    have k := card_le_card (sub_cl S p d)
    have e := site_six (d:=d) (x:=B (Z d p)) h ha (g.trans k)
    have l := card_pos.mpr ⟨p,deep_here pS d⟩
    have b := budget h.cap p d
    by_cases t : 3 ≤ (cluster S d p).card
    · have c := large_site h t
      omega
    · omega
  have l := sum_le_sum (s:=univ) (fun d _ => each d)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_cluster,sum_deep,
    sum_const,card_univ,jCard,smul_eq_mul] at l
  have c := card_pos.mpr ⟨p,sure (f:=high) (sub_here pS)⟩
  have t := total S (base p)
  have v := h.big
  have b := peak_big ha v
  omega

theorem away_same (S : Board) (d : J) (t : F)
    (e : base p = base q) (k : B (Z d p) = B (Z d q)) :
    away S d p t = away S d q t := by
  unfold away T
  rw [e,k]

theorem stop_three (h : Cap 27 27 S) (s : Simple S a)
    (e : 3 ≤ (site S d a x).card) : (rest S d a).card = 0 := by
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := two_lt_card_iff.mp e
  obtain ⟨i,hi⟩ := meet hp hq (fun m => pq (s _ (in_box.mp hp).1 _ (in_box.mp hq).1 m))
  obtain ⟨j,hj⟩ := meet hp hr (fun m => pr (s _ (in_box.mp hp).1 _ (in_box.mp hr).1 m))
  obtain ⟨k,hk⟩ := meet hq hr (fun m => qr (s _ (in_box.mp hq).1 _ (in_box.mp hr).1 m))
  have no (t : F) (f : W d t p = W d t q) (g : W d t p = W d t r) : False := by
    have a₁ : p ∈ matchW S d p t := sure (cl_here (site_here hp).1 _)
    have a₂ : q ∈ matchW S d p t := in_box.mpr ⟨by rw [site_eq hp];exact hq,f.symm⟩
    have a₃ : r ∈ matchW S d p t := in_box.mpr ⟨by rw [site_eq hp];exact hr,g.symm⟩
    have g' := one_t h d p t
    have e' := triple a₁ a₂ a₃ pq pr qr
    omega
  have ij : i ≠ j := by rintro rfl;exact no _ hi hj
  have ik : i ≠ k := by rintro rfl;exact no _ hi (hi.trans hk)
  have jk : j ≠ k := by rintro rfl;exact no _ (hj.trans hk.symm) hj
  have b₁ := match_stop h hp hq pq hi
  have b₂ := match_stop h hp hr pr hj
  have b₃ := match_stop h hq hr qr hk
  rw [away_same S d k ((site_here hq).2.1.trans (site_here hp).2.1.symm)
    ((site_here hq).2.2.trans (site_here hp).2.2.symm)] at b₃
  have zt (t : F) : (away S d p t).card = 0 := by
    rcases spare i j k t ij ik jk with rfl|rfl|rfl <;> assumption
  rw [← (site_here hp).2.1,← all_t S d p]
  simp [zt]

theorem pair_four (h : Large S) (ha : Peak S a) (e : 2 ≤ (site S d a x).card) :
    (rest S d a).card ≤ 4 := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp e
  exact site_four h ha hp hq (fun m => ne (peak_simple h ha _ (in_box.mp hp).1 _ (in_box.mp hq).1 m))

theorem big_four (h : Large S) (ha : Peak S a) (m : 4 ≤ (cell S a).card)
    (d : J) : (rest S d a).card ≤ 4 := by
  by_contra! b
  have t : ∀ x, (site S d a x).card ≤ 1 := by
    intro x
    by_contra! hn
    exact Nat.not_lt_of_le (pair_four h ha hn) b
  have g := box_bound (s:=cell S a) (f:=fun p => B (Z d p)) t
  rw [fCard] at g
  omega

theorem site_small (d : J) (h : ∀ x, (site S d a x).card ≤ 2) (v : F) :
    (box (cell S a) (fun p => z d (mid p)) v).card ≤ 2 := by
  by_contra! hs
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (box (cell S a) (fun p => z d (mid p)) v).card by omega)
  obtain ⟨pA,rfl⟩ := in_box.mp hp
  have e : box (cell S a) (fun p => z d (mid p)) (z d (mid p)) = cluster S d p := by
    ext q
    rw [in_box,in_cluster,(in_box.mp pA).2]
  rw [e,cluster,(in_box.mp pA).2] at hs
  exact Nat.not_lt_of_le (h _) hs

theorem peak_three (h : Large S) (ha : Peak S a) : (cell S a).card = 3 := by
  have g := peak_big ha h.big
  by_contra hn
  have m : 4 ≤ (cell S a).card := by omega
  have l := big_four h ha m
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (cell S a).card by omega)
  have ht := total S a
  have n := h.big
  have s := peak_simple h ha
  have su := s.one hp
  have sq := card_pos.mpr ⟨p,sub_here (in_box.mp hp).1⟩
  have k (d : J) : (rest S d a).card + 2*(cluster S d p).card ≤ 8 := by
    have o := budget_out h.cap (in_box.mp hp).1 d
    rw [(in_box.mp hp).2] at o
    by_cases c : 3 ≤ (cluster S d p).card
    · have t := c
      rw [cluster,(in_box.mp hp).2] at t
      have e := stop_three h.cap s t
      omega
    · have e := l d
      omega
  have e := sum_le_sum (s:=univ) (fun d _ => k d)
  rw [sum_add_distrib,← mul_sum,sum_cluster,(in_box.mp hp).2,sum_const,card_univ,jCard,smul_eq_mul] at e
  have u : (cell S a).card ≤ 5 := by omega
  have i := l none
  have j := l (some 0)
  have w := l (some 1)
  have y := l (some (-1))
  rw [jsum] at ht
  have all (d : J) (x : F) : (site S d a x).card ≤ 2 := by
    by_contra! b
    have h₀ := stop_three h.cap s b
    rcases d with _|d
    · omega
    · rcases tri d with rfl|rfl|rfl <;> omega
  have xy := planar (s:=cell S a) (X:=fun p => (mid p).2) (Y:=fun p => (mid p).1)
    (fun t => site_small (some t) (all _)) (site_small none (all _))
  omega

theorem Large.max (h : Large S) (v : V) : (cell S v).card ≤ 3 := by
  obtain ⟨a,ha⟩ := peak_exists S
  exact (ha v).trans_eq (peak_three h ha)
theorem Large.peak (h : Large S) (ha : (cell S a).card = 3) : Peak S a :=
  fun v => (h.max v).trans_eq ha.symm

end Cube27
