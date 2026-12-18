import Gardner

/-! ## Energy -/

namespace Fifths
open Finset Real
noncomputable section

def value (e : Site × Site) := Curve.weight e.1 e.2

variable {S : Finset Site} {N l A : ℕ}

lemma energy_arcs (b : S ⊆ board N) (v : N ≤ 2^l) :
    Curve.energy S = (∑ e ∈ arcs S (2^l), value e) / 2 := by
  have h : ∑ e ∈ arcs S (2^l), value e = ∑ e ∈ S ×ˢ S, value e := by
    apply sum_subset (filter_subset ..)
    intro e he j
    have t := mem_product.mp he
    have g : height e.1 e.2 ≤ 2^l :=
      (Nat.div_le_self _ _).trans ((board_span (b t.1) (b t.2)).trans v)
    have d : e.2 = e.1 := not_ne_iff.mp fun z => j (mem_filter.mpr ⟨he,z,g⟩)
    rw [value,d,Curve.weight_self]
  rw [h,sum_product]
  rfl

lemma arc_shells (u : ∀ H : ℕ, 0 < H → (arcs S H).card ≤ A*H) (l : ℕ) :
    ∑ e ∈ arcs S (2^l), value e ≤ 2*((l:ℝ)+1)*A := by
  induction l with
  | zero =>
    rw [pow_zero,Nat.cast_zero]
    have h : (arcs S 1).card ≤ A := by simpa using u 1 Nat.one_pos
    apply (sum_le_sum (s:=arcs S 1) (fun e _ => Curve.weight_le e.1 e.2)).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr h,Nat.cast_nonneg (α:=ℝ) A]
  | succ l ih =>
    let T := arcs S (2^(l+1)) \ arcs S (2^l)
    have sub : arcs S (2^l) ⊆ arcs S (2^(l+1)) := by
      intro e he
      obtain ⟨a,b,c,h⟩ := mem_arcs.mp he
      exact mem_arcs.mpr ⟨a,b,c,h.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    have p : (0:ℝ) < 2^l := by positivity
    have cost : ∑ e ∈ T, value e ≤ 2*(A:ℝ) := by
      have g : T.card ≤ A*2^(l+1) := (card_le_card sdiff_subset).trans (u _ (by positivity))
      calc
        _ ≤ ∑ _ ∈ T, ((2:ℝ)^l)⁻¹ := by
          apply sum_le_sum
          intro e he
          obtain ⟨t,y⟩ := mem_sdiff.mp he
          obtain ⟨a,b,c,_⟩ := mem_arcs.mp t
          have h : 2^l < height e.1 e.2 :=
            lt_of_not_ge fun v => y (mem_arcs.mpr ⟨a,b,c,v⟩)
          apply inv_anti₀ p
          exact_mod_cast h.le
        _ = T.card * ((2:ℝ)^l)⁻¹ := by simp
        _ ≤ A * (2:ℝ)^(l+1) * ((2:ℝ)^l)⁻¹ := by gcongr; exact_mod_cast g
        _ = _ := by rw [pow_succ]; field_simp; ring
    rw [← sum_sdiff sub,Nat.cast_succ]
    dsimp only [T] at cost
    linarith only [cost,ih]

lemma energy_bound (b : S ⊆ board N) (v : N ≤ 2^l)
    (u : ∀ H : ℕ, 0 < H → (arcs S H).card ≤ A*H) :
    Curve.energy S ≤ ((l:ℝ)+1)*A := by
  rw [energy_arcs b v]
  linarith only [arc_shells u l]

end
end Fifths

/-! ## Rate -/

namespace Fifths
open Finset Real
noncomputable section

variable {N k m R B : ℕ}

lemma Window.rate_card (w : Window N m) (p : 8 ≤ m) (low : N ≤ k^B)
    (big : 8 ≤ k) (small : k ≤ N^2) :
    log (base m) ≤ (5:ℝ) * B * rate k := by
  obtain ⟨a,b⟩ := w.lower (by omega)
  have u : 8 ≤ N := (p.trans a).trans b
  have c : (1:ℝ) < log k := by
    have i : (↑(2^3:ℕ):ℝ) ≤ k := by exact_mod_cast big
    have j := log_le_log (by positivity) i
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at j
    norm_num at j
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have y : log (log k) ≤ (5:ℝ)*m := by
    have e := log_le_log (by positivity : (0:ℝ) < k) (Nat.cast_le.mpr
      (small.trans (Nat.pow_le_pow_left (w.bits_le p).1 2)))
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,log_pow,log_pow,Nat.cast_ofNat] at e
    have t : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have v : 2 * bits m 8 ≤ 2^(5*m) := by
      have j := Nat.mul_le_mul_left 2 ((Nat.le_succ _).trans (bits_small (by omega) p))
      apply j.trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have f : log k ≤ (↑(2^(5*m):ℕ):ℝ) := e.trans
      ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Nat.cast_nonneg _) t)
        (by norm_num : (0:ℝ) ≤ 2)).trans (by exact_mod_cast v))
    apply (log_le_log (by linarith) f).trans
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    push_cast
    exact mul_le_of_le_one_right (by positivity) t
  have bh : 0 < base m := by omega
  have v := log_le_log (show 0 < (↑(base m^m:ℕ):ℝ) by positivity)
    (Nat.cast_le.mpr (w.1.trans low))
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow] at v
  rw [rate,← mul_div_assoc,le_div_iff₀ (log_pos c)]
  apply (mul_le_mul_of_nonneg_left y (log_nn (by omega : 0 < base m))).trans
  linarith only [v]

lemma radius_five (r : R^4 ≤ 16*k) :
    (R:ℝ)^5 ≤ 32 * (k:ℝ)^((5:ℝ)/4) := by
  apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),show (5:ℝ)/4*↑(4:ℕ) = ↑(5:ℕ)
    by norm_num,Real.rpow_natCast]
  have h := Nat.pow_le_pow_left r 5
  rw [mul_pow] at h
  have v : ((R:ℝ)^4)^5 ≤ 16^5*(k:ℝ)^5 := by exact_mod_cast h
  exact le_trans (le_of_eq (by ring)) (v.trans_eq (by ring))

def edgeScale (k : ℕ) (C : ℝ) := (k:ℝ)^((5:ℝ)/4) * exp (C * rate k)

lemma absorb_edges (w : Window N m) (p : 8 ≤ m) (low : N ≤ k^B)
    (big : 8 ≤ k) (small : k ≤ N^2) (r : R^4 ≤ 16*k) (L : ℕ) :
    (base m:ℝ) * (4644 * ((base m:ℝ)^L)^2 * (R:ℝ)^5) ≤
      edgeScale k (((2*L+19:ℕ):ℝ) * (5 * B)) := by
  have u : (4644:ℝ)*32 ≤ (base m:ℝ)^18 := by
    have b : 4644*32 ≤ base m^18 := le_trans (by decide : 4644*32 ≤ 2^18)
      (Nat.pow_le_pow_left (base_two _) _)
    exact_mod_cast b
  have g : (base m:ℝ)^(2*L+19) ≤ exp (((2*L+19:ℕ):ℝ) * (5*B) * rate k) := by
    have a : 0 < (base m:ℝ) := by exact_mod_cast (by have := base_two m; omega : 0 < base m)
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (w.rate_card p low big small) (by positivity)
  let h := (base m:ℝ)
  let K := (k:ℝ)^((5:ℝ)/4)
  calc
    _ ≤ h*(4644*(h^L)^2*(32*K)) := by
      unfold K h
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (radius_five r) (by positivity)) (by positivity)
    _ = (4644*32) * (h*(h^L)^2*K) := by ring
    _ ≤ h^18 * (h*(h^L)^2*K) :=
      mul_le_mul_of_nonneg_right u (by unfold K h; positivity)
    _ = K * h^(2*L+19) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left g (by unfold K; positivity)

end
end Fifths

/-! ## Edges -/

namespace Fifths
open Finset Real
noncomputable section

/-- Quantitative lattice version of both estimates, with directed pairs for arcs.
The energy counts every unordered pair once. -/
theorem integer_estimates (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ (N : ℕ) (S : Finset Site), K ≤ S.card →
      N ≤ S.card^B → S ⊆ board N → Cap S →
      (∀ H : ℕ, 1 ≤ H → ((arcs S H).card:ℝ) ≤ edgeScale S.card C * H) ∧
      Curve.energy S ≤ edgeScale S.card C := by
  let J := 4*B+10
  let L := loss 2 J
  have j : 10 ≤ J := by unfold J; omega
  obtain ⟨k,a⟩ := unconditional_threshold J j
  refine ⟨((2*L+19:ℕ):ℝ) * (5 * J),by positivity,(k+4)^2+8,fun N S u d s c => ?_⟩
  have b : 8 ≤ S.card := by omega
  have z : S.card ≤ N^2 := (card_le_card s).trans_eq (card_board N)
  have hn : k+4 ≤ N := by
    by_contra! e
    have := Nat.pow_lt_pow_left e (by decide : (2:ℕ) ≠ 0)
    omega
  obtain ⟨R,r,t⟩ := fourth (by omega : 0 < S.card)
  have rp : 1 ≤ R := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero (by omega : R ≤ 0)] at r
    omega
  have nr : N ≤ R^J := by
    apply (d.trans (Nat.pow_le_pow_left r _)).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right rp (by unfold J; omega)
  obtain ⟨m,p,w,sc,pc⟩ := a N (by omega) R nr (radius_le (by omega) z t)
  have low := d.trans (Nat.pow_le_pow_right (by omega : 1 ≤ S.card)
    (show B ≤ J by unfold J; omega))
  let D := 4644 * (base m^L)^2 * R^5
  have g (H : ℕ) (hp : 0 < H) : (arcs S H).card ≤ D*H := finite_secants sc pc r s c hp
  let W := edgeScale S.card (((2*L+19:ℕ):ℝ) * (5*J))
  have q : (base m:ℝ) * (D:ℝ) ≤ W := by
    unfold D
    push_cast
    exact absorb_edges w p low b z t L
  constructor
  · intro H h
    have v : (D:ℝ) ≤ W := (le_mul_of_one_le_left (by positivity)
      (show (1:ℝ) ≤ base m by exact_mod_cast (le_trans (by decide) (base_two m) : 1 ≤ base m))).trans q
    exact (Nat.cast_le (α:=ℝ) |>.mpr (g _ h)).trans (by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right v (by positivity))
  · obtain ⟨v,y⟩ := w.bits_le p
    exact (energy_bound s v g).trans ((mul_le_mul_of_nonneg_right
      (show (bits m 8:ℝ)+1 ≤ base m by exact_mod_cast y) (Nat.cast_nonneg _)).trans q)

end
end Fifths

/-! ## Cutoff -/

namespace Fifths
open Finset Real
noncomputable section

/-- A canonical representative with the lexicographically smaller endpoint first. -/
def shortPairs (S : Finset Site) (H : ℝ) : Finset (Site × Site) := by
  classical
  exact (S ×ˢ S).filter fun e =>
    (e.1 0 < e.2 0 ∨ e.1 0 = e.2 0 ∧ e.1 1 < e.2 1) ∧ (height e.1 e.2:ℝ) ≤ H

lemma short_sub (S : Finset Site) {H : ℝ} (h : 1 ≤ H) :
    shortPairs S H ⊆ arcs S ⌊H⌋₊ := by
  intro e he
  obtain ⟨p,d,b⟩ := mem_filter.mp he
  obtain ⟨a,f⟩ := mem_product.mp p
  refine mem_arcs.mpr ⟨a,f,?_,(Nat.le_floor_iff (by linarith : 0 ≤ H)).mpr b⟩
  intro u
  rw [u] at d
  omega

/-- Both integer-board estimates, with unordered pairs and arbitrary real cutoffs. -/
theorem lattice_estimates (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ (N : ℕ) (S : Finset Site), K ≤ S.card →
      N ≤ S.card^B → S ⊆ board N → Cap S →
      (∀ H : ℝ, 1 ≤ H → ((shortPairs S H).card:ℝ) ≤ edgeScale S.card C * H) ∧
      Curve.energy S ≤ edgeScale S.card C := by
  obtain ⟨C,p,K,u⟩ := integer_estimates B
  refine ⟨C,p,K,fun N S k b w c => ?_⟩
  obtain ⟨f,g⟩ := u N S k b w c
  refine ⟨fun H h => ?_,g⟩
  have a := card_le_card (short_sub S h)
  have b0 : 0 ≤ H := by linarith
  have r : 1 ≤ ⌊H⌋₊ := (Nat.le_floor_iff b0).mpr (by simpa using h)
  apply (Nat.cast_le (α:=ℝ) |>.mpr a).trans
  exact (f _ r).trans (mul_le_mul_of_nonneg_left (Nat.floor_le b0)
    (by unfold edgeScale; positivity))

/-- All occupied sites and all sites on the secants of the given set. -/
def shadow (N : ℕ) (S : Finset Site) : Finset Site := by
  classical
  exact (board N).filter fun z => z ∈ S ∨ ∃ x ∈ S, ∃ y ∈ S, y ≠ x ∧ det x y z = 0

variable {N D l R m k : ℕ} {S : Finset Site}

lemma shadow_cover (b : S ⊆ board N) :
    shadow N S ⊆ S ∪ (range N).biUnion (hits S N) := by
  intro z h
  obtain ⟨hz,or⟩ := mem_filter.mp h
  by_cases u : z ∈ S
  · exact mem_union_left _ u
  obtain ⟨x,hx,y,hy,ne,h⟩ := or.resolve_left u
  obtain ⟨t,rfl⟩ := lattice_line ne h
  have d := along_bound ne (b hx) hz
  have p : 0 < t.natAbs := by
    apply Int.natAbs_pos.mpr
    intro e
    apply u
    rw [e,show along 0 (x,y) = x from funext fun i => by simp [along]]
    exact hx
  have lo := (Nat.le_mul_of_pos_left t.natAbs (height_pos ne)).trans d
  have k : t.natAbs-1+1 = t.natAbs := by omega
  have a : (x,y) ∈ arcs S (N/t.natAbs) :=
    mem_arcs.mpr ⟨hx,hy,ne,(Nat.le_div_iff_mul_le p).mpr d⟩
  refine mem_union_right _ (mem_biUnion.mpr ⟨t.natAbs-1,mem_range.mpr (by omega),?_⟩)
  simp only [hits,k]
  rcases Int.natAbs_eq t with e|e
  · exact mem_union_left _ (mem_image.mpr ⟨_,a,congrArg (fun v => along v (x,y)) e.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,a,congrArg (fun v => along v (x,y)) e.symm⟩)

lemma shadow_slope (b : S ⊆ board N) (p : 0 < N) (t : N ≤ 2^l)
    (h : ∀ H : ℕ, 0 < H → (arcs S H).card ≤ D * H) :
    (shadow N S).card ≤ (S.card + 2 * D * (l+1)) * N := by
  have a := (card_le_card (shadow_cover b)).trans (card_union_le ..)
  have f : ((range N).biUnion (hits S N)).card ≤ 2 * ∑ i ∈ range N, (arcs S (N/(i+1))).card := by
    apply card_biUnion_le.trans
    rw [mul_sum]
    refine sum_le_sum fun i _ => (card_union_le ..).trans ?_
    rw [two_mul]
    exact Nat.add_le_add card_image_le card_image_le
  have d : ∑ i ∈ range N, (arcs S (N/(i+1))).card ≤ D*((l+1)*N) := by
    apply le_trans _ (Nat.mul_le_mul_left _ (block_sum N l))
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono t) (by intros; omega))
    exact sum_le_sum fun i hi => h _ (Nat.div_pos (mem_range.mp hi) (by omega))
  linarith only [a,f,d,Nat.le_mul_of_pos_right S.card p]

lemma padded_radius (n : 4 ≤ N) (b : Nat.sqrt N ≤ R^4) : N ≤ R^10 := by
  have u : 2 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr n
  have r : 2 ≤ R := by
    by_contra! a
    have := b.trans (Nat.pow_le_pow_left (show R ≤ 1 by omega) _)
    omega
  have c : (Nat.sqrt N).succ ≤ R^5 := by
    rw [show 5 = 4+1 from rfl,pow_succ]
    have := Nat.mul_le_mul_left (R^4) r
    omega
  exact (Nat.lt_succ_sqrt' N).le.trans ((Nat.pow_le_pow_left c 2).trans_eq (by ring))

end
end Fifths

/-! ## Shadow -/

namespace Fifths
open Finset Real
noncomputable section

variable {N R A m L k t E : ℕ} {S : Finset Site}

lemma shadow_absorb (b : S.card ≤ R^4) (a : S ⊆ board N) (c : Cap S)
    (p : 8 ≤ m) (w : Window N m)
    (sc : Conditions N R (base m^L) (base m^(A+1)*R^2) 20)
    (pc : PointCount N R (base m^(A+1)*R^2) 20) :
    (shadow N S).card ≤ (base m^(2*L+15)*R^5)*N := by
  obtain ⟨v,e⟩ := w.bits_le p
  have z := shadow_slope a sc.board_pos v (fun _ h => finite_secants sc pc b a c h)
  have f : S.card ≤ R^5 := b.trans (Nat.pow_le_pow_right sc.rad_pos (by decide))
  let H := base m
  have x : 1 ≤ H := le_trans (by decide) (base_two _)
  have g : 9289 ≤ H^14 := le_trans (by decide : 9289 ≤ 2^14) (Nat.pow_le_pow_left (base_two m) _)
  have y : 1 ≤ (H^L)^2*H := Nat.mul_pos (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ x)) x
  apply z.trans
  apply Nat.mul_le_mul_right _
  calc
    _ ≤ 9289 * ((H^L)^2 * H) * R^5 := by
      have j := Nat.mul_le_mul_left (9288 * (H^L)^2 * R^5) e
      have k := Nat.mul_le_mul_right (R^5) y
      change S.card + 2*(4644*(H^L)^2*R^5)*(bits m 8+1) ≤ _
      change _ ≤ 9288 * (H^L)^2 * R^5 * H at j
      linarith only [f,j,k]
    _ ≤ H^14 * ((H^L)^2 * H) * R^5 := by gcongr
    _ = _ := by unfold H; ring

theorem shadow_power :
    ∃ K : ℕ, ∀ N ≥ K, ∀ S : Finset Site, S ⊆ board N → Cap S →
      ∃ m : ℕ, 8 ≤ m ∧ Window N m ∧
        (shadow N S).card^4 ≤ base m^(gridExp 2) * (max S.card (Nat.sqrt N))^5 * N^4 := by
  obtain ⟨k,f⟩ := unconditional_threshold 10 le_rfl
  refine ⟨k+4,fun N n S a c => ?_⟩
  let u := max S.card (Nat.sqrt N)
  have s : Nat.sqrt N ≤ u := le_max_right ..
  have l : 0 < u := lt_of_lt_of_le (Nat.sqrt_pos.mpr (by omega)) s
  obtain ⟨R,b,t⟩ := fourth l
  have y : u ≤ N^2 := max_le ((card_le_card a).trans_eq (card_board N))
    ((Nat.sqrt_le_self N).trans (Nat.le_self_pow (by decide) _))
  obtain ⟨m,p,w,sc,pc⟩ := f N (by omega) R (padded_radius (by omega) (s.trans b))
    (radius_le (by omega) y t)
  have z := shadow_absorb (A:=2) ((le_max_left ..).trans b) a c p w sc pc
  refine ⟨m,p,w,(Nat.pow_le_pow_left z 4).trans ?_⟩
  have g := Nat.pow_le_pow_left t 5
  have j : 16^5 ≤ base m^20 := le_trans (by decide : 16^5 ≤ 2^20)
    (Nat.pow_le_pow_left (base_two m) _)
  rw [mul_pow]
  apply Nat.mul_le_mul_right _
  rw [mul_pow,show (R^5)^4 = (R^4)^5 by ring]
  rw [mul_pow] at g
  apply (Nat.mul_le_mul_left _ (g.trans (Nat.mul_le_mul_right _ j))).trans
  rw [gridExp]
  exact le_of_eq (by unfold u; ring)

lemma window_large {b : ℕ} (w : Window N m) (n : base b^(8*b) < N) : b ≤ m := by
  by_contra! r
  have u : base m ≤ base b := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) r.le)
  exact (not_le.mpr n) (w.2.trans ((Nat.pow_le_pow_left u _).trans
    (Nat.pow_le_pow_right (show 1 ≤ base b by have := base_two b; omega) (by omega))))

lemma padded_bound (n : 4 ≤ N) {e ε : ℝ} (b : e ≤ 1/4) (d : e ≤ ε)
    (u : (k:ℝ) ≤ (N:ℝ)^(4/5 - ε)) :
    (↑(max k (Nat.sqrt N)):ℝ) ≤ (N:ℝ)^(4/5-e) := by
  rw [Nat.cast_max]
  have w : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  apply max_le (u.trans (rpow_le_rpow_of_exponent_le w (by linarith)))
  have f : (↑(Nat.sqrt N):ℝ) ≤ (N:ℝ)^((1:ℝ)/2) := by
    apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/2*↑(2:ℕ) = 1 by norm_num,Real.rpow_one]
    exact_mod_cast Nat.sqrt_le' N
  exact f.trans (rpow_le_rpow_of_exponent_le w (by linarith))

lemma shadow_gap {e : ℝ} (ep : 0 < e) (w : Window N m) (p : 8 ≤ m)
    (v : (E:ℝ)+4 ≤ e*m) (h : t^4 ≤ base m^E * k^5 * N^4)
    (u : (k:ℝ) ≤ (N:ℝ)^(4/5-e)) :
    (base m:ℝ) * t ≤ (N:ℝ)^(2-e) := by
  obtain ⟨b,y⟩ := w.lower (by omega)
  have n : 0 < N := by omega
  have bh : 0 < base m := by omega
  by_cases z : t=0
  · rw [z,Nat.cast_zero,mul_zero]
    positivity
  have q : 0 < k := by
    by_contra! f
    rw [Nat.eq_zero_of_le_zero f,zero_pow (by decide : 5 ≠ 0),mul_zero,zero_mul] at h
    exact (not_le.mpr (pow_pos (Nat.pos_of_ne_zero z) 4)) h
  have tp := Nat.pos_of_ne_zero z
  have r := log_le_log (show 0 < (↑(base m^m:ℕ):ℝ) by positivity) (Nat.cast_le.mpr w.1)
  rw [Nat.cast_pow,log_pow] at r
  have l := log_le_log (show 0 < (↑(t^4:ℕ):ℝ) by positivity) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at l
  push_cast at l
  have g := log_le_log (by positivity) u
  rw [log_rpow (by positivity)] at g
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity)]
  linarith only [l,g,mul_le_mul_of_nonneg_left r ep.le,mul_le_mul_of_nonneg_right v (log_nn bh)]

end
end Fifths

/-! ## Decay -/

namespace Fifths
open Finset Real
noncomputable section

/-- A uniform power saving in the number of occupied or blocked sites. -/
theorem shadow_decay {ε δ : ℝ} (hp : 0 < ε) (dp : 0 < δ) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ S : Finset Site, S ⊆ board N → Cap S →
      (S.card:ℝ) ≤ (N:ℝ)^(4/5-ε) →
      ((shadow N S).card:ℝ) ≤ δ * (N:ℝ)^(2-min ε (1/4)) := by
  let e := min ε (1/4)
  have ep : 0 < e := lt_min hp (by norm_num)
  obtain ⟨j,a⟩ := shadow_power
  obtain ⟨b,t⟩ := exists_nat_gt (max (((gridExp 2:ℝ)+4)/e) (1/δ))
  obtain ⟨t1,t2⟩ := max_lt_iff.mp t
  refine ⟨j + base b^(8*b)+4,fun N n S s c v => ?_⟩
  obtain ⟨m,p,w,f⟩ := a N (by omega) S s c
  have r := window_large (b:=b) w (by omega)
  have l : (gridExp 2:ℝ)+4 ≤ e*m := by
    rw [mul_comm]
    exact (div_le_iff₀ ep).mp (t1.le.trans (Nat.cast_le.mpr r))
  have u : (1:ℝ) ≤ δ * base m := by
    rw [mul_comm]
    exact (div_le_iff₀ dp).mp (t2.le.trans
      (Nat.cast_le.mpr (r.trans (w.lower (by omega)).1)))
  have h := shadow_gap ep w p l f
    (padded_bound (by omega) (min_le_right ..) (min_le_left ..) v)
  calc
    _ ≤ (δ * base m) * (shadow N S).card :=
      le_mul_of_one_le_left (by positivity) u
    _ = δ * ((base m:ℝ) * (shadow N S).card) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left h dp.le

/-- The little-o conclusion, uniform over all caps in each square. -/
theorem sparse_shadow {ε δ : ℝ} (hp : 0 < ε) (dp : 0 < δ) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ S : Finset Site, S ⊆ board N → Cap S →
      (S.card:ℝ) ≤ (N:ℝ)^(4/5-ε) → ((shadow N S).card:ℝ) ≤ δ * (N:ℝ)^2 := by
  obtain ⟨k,a⟩ := shadow_decay hp dp
  refine ⟨k+1,fun N n S s c v => (a N (by omega) S s c v).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ dp.le
  rw [← Real.rpow_two]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
    (sub_le_self _ (le_min hp.le (by norm_num)))

end
end Fifths
