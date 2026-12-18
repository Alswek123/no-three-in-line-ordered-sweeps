import MaxLabels

namespace MCap
open Finset

structure Frame (p n : ℕ) : Prop where
  pos : 0 < p
  lo : 1000*p^3 ≤ n
  hi : n ≤ 64000*p^3

def margin (p n : ℕ) (x : ℤ) : Prop :=
  8*(p:ℤ)^3 ≤ p*x ∧ p*x + 8*(p:ℤ)^3 < n

noncomputable def box (p n : ℕ) : Finset Pt := by
  classical
  exact (board (64000*p^2)).filter fun a => margin p n a.1 ∧ margin p n a.2

variable {p q m n : ℕ}

lemma box_card (p n : ℕ) : (box p n).card ≤ 64000^2*p^4 := by
  classical
  unfold box
  exact (card_filter_le _ _).trans (by rw [board_card]; exact le_of_eq (by ring))

lemma box_mem (f : Frame p n) {A : Pt} :
    A ∈ box p n ↔ margin p n A.1 ∧ margin p n A.2 := by
  classical
  have po : (0:ℤ) < p := by exact_mod_cast f.pos
  have up : (n:ℤ) ≤ 64000*(p:ℤ)^3 := by exact_mod_cast f.hi
  have b (x : ℤ) (hx : margin p n x) : 0 ≤ x ∧ x < ↑(64000*p^2:ℕ) := by
    have ps : 0 < (p:ℤ)^3 := by positivity
    unfold margin at hx
    push_cast
    constructor
    · exact nonneg_of_mul_nonneg_right (by linarith only [hx,ps] : 0 ≤ (p:ℤ)*x) po
    · apply lt_of_mul_lt_mul_left _ po.le
      linarith only [hx,ps,up]
  rw [box,mem_filter,mem_board]
  exact ⟨And.right,fun h => ⟨⟨b _ h.1,b _ h.2⟩,h⟩⟩

lemma box_nonempty (f : Frame p n) : (box p n).Nonempty := by
  have lo : 1000*(p:ℤ)^3 ≤ n := by exact_mod_cast f.lo
  have po : (0:ℤ) < p := by exact_mod_cast f.pos
  have t : margin p n (10*(p:ℤ)^2) := by
    unfold margin
    constructor <;> linarith only [lo,show 0 < (p:ℤ)^3 by positivity]
  exact ⟨_,(box_mem f (A := (10*(p:ℤ)^2,10*(p:ℤ)^2))).mpr ⟨t,t⟩⟩

lemma offset_bounds (h : Good p q m) {i : Label} (hi : Valid p q m i) :
    |(offset p q m i).1| ≤ 8*(p:ℤ)^3 ∧ |(offset p q m i).2| ≤ 8*(p:ℤ)^3 := by
  have big := h.thin
  have qp := h.qhi
  have pn := h.prime.pos
  unfold Valid at hi
  have tl : (i.t:ℤ) ≤ p := by omega
  have xl : (i.x:ℤ) ≤ p := by omega
  have ql : (q:ℤ) ≤ p := by omega
  have yl : (↑(i.x^2%p):ℤ) ≤ p := by exact_mod_cast (Nat.mod_lt _ pn).le
  have u : |liftR p m i.t i.r| ≤ 2*(p:ℤ) := by
    unfold liftR
    rw [abs_le]
    split <;> omega
  have q1 : |(q:ℤ)*i.t| ≤ (p:ℤ)^2 := by
    rw [abs_of_nonneg (by positivity),sq (p:ℤ)]
    exact mul_le_mul ql tl (by positivity) (by positivity)
  have q2 : |(q:ℤ)*liftR p m i.t i.r| ≤ 2*(p:ℤ)^2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q:ℤ))]
    exact (mul_le_mul ql u (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
  have pp : (p:ℤ)^2 ≤ (p:ℤ)^3 := pow_le_pow_right₀ (by omega) (by decide)
  have x1 : |(p:ℤ)*i.x| ≤ (p:ℤ)^2 := by
    rw [abs_of_nonneg (by positivity),sq (p:ℤ)]
    exact mul_le_mul_of_nonneg_left xl (by positivity)
  have y1 : |(p:ℤ)*↑(i.x^2%p)| ≤ (p:ℤ)^2 := by
    rw [abs_of_nonneg (by positivity),sq (p:ℤ)]
    exact mul_le_mul_of_nonneg_left yl (by positivity)
  have u1 : |liftR p m i.t i.r ^ 2| ≤ 4*(p:ℤ)^2 := by
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) u 2).trans (by ring_nf; exact le_rfl)
  have t1 : |(i.t:ℤ)^2| ≤ (p:ℤ)^2 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) tl 2
  have aux (a b c : ℤ) (ha : |a| ≤ (p:ℤ)^2) (hb : |b| ≤ 4*(p:ℤ)^2)
      (hc : |c| ≤ (p:ℤ)^2) : |a + p*(b+c)| ≤ 8*(p:ℤ)^3 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℤ))]
    have mid : |b+c| ≤ 5*(p:ℤ)^2 :=
      (abs_add_le b c).trans (by linarith only [hb,hc])
    linarith only [ha,pp,mul_le_mul_of_nonneg_left mid (by positivity : 0 ≤ (p:ℤ)),
      show 0 ≤ (p:ℤ)^3 by positivity]
  exact ⟨aux _ _ _ q1 (by simp only [para]; linarith only [q2,sq_nonneg (p:ℤ)]) x1,aux _ _ _ t1 u1 y1⟩

lemma site_board (h : Good p q m) (f : Frame p n) (A : ℕ → Pt)
    {i : Label} (hi : Valid p q m i) (ha : A i.t ∈ box p n) : site p q m A i ∈ board n := by
  obtain ⟨u,v⟩ := offset_bounds h hi
  obtain ⟨a,b⟩ := (box_mem f).mp ha
  rw [abs_le] at u v
  unfold margin at a b
  simp only [mem_board, site,zoom,Prod.fst_add,Prod.snd_add]
  omega

end MCap
