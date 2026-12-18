import GridPackets
import Mathlib.Data.Fintype.BigOperators

/-! ## Fan -/

namespace Fifths
open Finset

lemma common_symm (x y : Site) : common x y = common y x := by
  unfold common
  rw [← Int.natAbs_neg (y 0-x 0),← Int.natAbs_neg (y 1-x 1),neg_sub,neg_sub]

def fan (V : Finset Site) (H : ℕ) (x : Site) (g : ℕ) :=
  V.filter (fun y => y ≠ x ∧ common x y = g ∧ height x y ≤ H)

variable {X V S : Finset Site} {x y z : Site} {H g : ℕ}

lemma mem_fan : y ∈ fan V H x g ↔ y ∈ V ∧ y ≠ x ∧ common x y = g ∧ height x y ≤ H :=
  mem_filter

lemma fan_rev (hy : y ∈ fan V H x g) (hx : x ∈ X) : x ∈ fan X H y g := by
  obtain ⟨_,ne,e,h⟩ := mem_fan.mp hy
  exact mem_fan.mpr ⟨hx,ne.symm,(common_symm y x).trans e,(height_symm y x).trans_le h⟩

lemma fan_triangle (a : y ∈ fan V H x g) (b : z ∈ fan V H x g) (n : z ≠ y) :
    g ∈ (common y z).divisors ∧ height y z ≤ 2*H := by
  obtain ⟨_,ny,ey,hy⟩ := mem_fan.mp a
  obtain ⟨_,_,ez,hz⟩ := mem_fan.mp b
  have p := common_pos ny
  rw [ey] at p
  have e : res g y = res g z :=
    (res_iff.mpr (dvd_of_eq ey.symm)).symm.trans (res_iff.mpr (dvd_of_eq ez.symm))
  refine ⟨Nat.mem_divisors.mpr ⟨res_iff.mp e,(common_pos n).ne'⟩,
    height_of_span p (res_iff.mp e) ?_ n⟩
  have v (i) : (z i-y i).natAbs ≤ g*(2*H) := by
    rw [show z i-y i = (z i-x i) - (y i-x i) by ring]
    apply (Int.natAbs_sub_le _ _).trans
    refine (Nat.add_le_add (delta_le x z i) (delta_le x y i)).trans ?_
    rw [← height_span,← height_span,ey,ez,← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  exact max_le (v 0) (v 1)

lemma vertical_card (c : Cap S) (u : ℤ) (f : ∀ x ∈ S, x 0 = u) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,a,b,e⟩ := two_lt_card.mp h
  exact c x hx y hy z hz a.symm b.symm e.symm
    (by simp [det,f x hx,f y hy,f z hz])

/-- For a fixed gcd there are at most two partners for each first step. -/
lemma fan_card (c : Cap S) (h : 0 < H) (x : Site) (g : ℕ) :
    (fan S H x g).card ≤ 6*H := by
  let I := Icc (-(H:ℤ)) (H:ℤ)
  have e : I.card ≤ 3*H := by unfold I; rw [Int.card_Icc]; omega
  let f (y : Site) := step x y 0
  have t : (fan S H x g).card ≤ 2*I.card := by
    apply card_le_mul_card_image_of_maps_to (f:=f)
    · intro y hy
      obtain ⟨_,ne,_,d⟩ := mem_fan.mp hy
      have i := (step_le ne 0).trans d
      unfold f
      exact mem_Icc.mpr (by omega)
    · intro t _
      apply vertical_card (c.sub ((filter_subset _ _).trans (filter_subset _ _)))
        (x 0 + (g:ℤ)*t)
      intro y hy
      obtain ⟨a,b⟩ := mem_filter.mp hy
      have d := step_mul x y 0
      unfold f at b
      rw [(mem_fan.mp a).2.2.1,b] at d
      omega
  omega

end Fifths

/-! ## Wedge -/

namespace Fifths
open Finset

def candidates (X : Finset Site) (D : Site → Finset ℕ) :=
  X.biUnion (fun x => ({x} : Finset Site) ×ˢ D x)

def cross (X V : Finset Site) (H : ℕ) :=
  (X ×ˢ V).filter fun e => e.2 ≠ e.1 ∧ height e.1 e.2 ≤ H

variable {X V : Finset Site} {D : Site → Finset ℕ} {H L : ℕ}

lemma mem_candidates {i : Site × ℕ} :
    i ∈ candidates X D ↔ i.1 ∈ X ∧ i.2 ∈ D i.1 := by
  rcases i with ⟨x,g⟩
  simp [candidates,eq_comm]

lemma candidates_card (h : ∀ x ∈ X, (D x).card ≤ L) :
    (candidates X D).card ≤ X.card * L := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum h

lemma cross_bound (h : ∀ x ∈ X, ∀ y ∈ V, common x y ∈ D x) (H : ℕ) :
    (cross X V H).card ≤ ∑ i ∈ candidates X D, (fan V H i.1 i.2).card := by
  let I := candidates X D
  have sub : cross X V H ⊆ I.biUnion
      (fun i => ({i.1} : Finset Site) ×ˢ fan V H i.1 i.2) := by
    rintro ⟨x,y⟩ he
    obtain ⟨a,n,d⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp a
    exact mem_biUnion.mpr ⟨(x,common x y),mem_candidates.mpr ⟨hx,h x hx y hy⟩,
      mem_product.mpr ⟨mem_singleton_self _,mem_fan.mpr ⟨hy,n,rfl,d⟩⟩⟩
  simpa using (card_le_card sub).trans card_biUnion_le

lemma wedge_bound (c : Cap X) (d : DivBound V L) (hp : 0 < H) (D : Site → Finset ℕ) :
    (∑ i ∈ candidates X D, (fan V H i.1 i.2).offDiag.card) ≤
      (arcs V (2*H)).card * (6*H*L) := by
  let F (i : Site × ℕ) := (fan V H i.1 i.2).offDiag
  refine count_cover _ _ F ?_ _ ?_
  · intro i _ e he
    obtain ⟨a,b,n⟩ := mem_offDiag.mp he
    exact mem_arcs.mpr ⟨(mem_fan.mp a).1,(mem_fan.mp b).1,n.symm,(fan_triangle a b n.symm).2⟩
  intro e he
  obtain ⟨x,y,n,_⟩ := mem_arcs.mp he
  let G := (common e.1 e.2).divisors
  let I := (candidates X D).filter fun i => e ∈ F i
  refine le_trans (b := 6*H*G.card) ?_ (Nat.mul_le_mul_left _ (d _ x _ y n))
  refine card_le_mul_card_image_of_maps_to (s:=I) (f:=Prod.snd) ?_ _ ?_
  · intro i hi
    obtain ⟨a,b,_⟩ := mem_offDiag.mp (mem_filter.mp hi).2
    exact (fan_triangle a b n).1
  intro g _
  apply le_trans _ (fan_card c hp e.1 g)
  apply card_le_card_of_injOn Prod.fst
  · intro i hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    obtain ⟨j,b⟩ := mem_filter.mp hi
    rw [← hg]
    exact fan_rev (mem_offDiag.mp b).1 (mem_candidates.mp j).1
  · intro i hi j hj a
    exact Prod.ext a ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

end Fifths

/-! ## Mixed -/

namespace Fifths
open Finset

variable {X V : Finset Site} {H L R : ℕ}

lemma fan_cost (u : R ≤ H) (C : Finset Site) :
    H*R*C.card ≤ 2*H^2 + R^2*C.offDiag.card := by
  rcases le_total (R*C.card) (2*H) with h|h
  · apply le_trans _ (Nat.le_add_right _ _)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)
  rw [offDiag_card]
  by_cases z : C.card = 0
  · simp [z]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero z
  rw [hm,Nat.mul_succ (m+1) m,Nat.add_sub_cancel]
  have f : H ≤ R*m := by rw [hm,Nat.mul_succ] at h; omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right R f)).trans
    ((le_of_eq (by ring : R*m*R*(m+1) = R^2*((m+1)*m))).trans (Nat.le_add_left _ _))

/-- A bounded list of possible gcds at each external pivot suffices. -/
theorem mixed (c : Cap X) (d : DivBound V L) (hp : 0 < H) (u : R ≤ H)
    (D : Site → Finset ℕ) (hs : ∀ x ∈ X, (D x).card ≤ L)
    (cover : ∀ x ∈ X, ∀ y ∈ V, common x y ∈ D x) :
    R * (cross X V H).card ≤ 2*H*X.card*L + 6*R^2*L*(arcs V (2*H)).card := by
  let I := candidates X D
  have a := sum_le_sum (s:=I) (fun i _ => fan_cost u (fan V H i.1 i.2))
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at a
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_left _ (cross_bound cover H)).trans (a.trans ?_)
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (candidates_card hs))
    (Nat.mul_le_mul_left _ (wedge_bound c d hp D)))
  exact le_of_eq (by ring)

def Bridges (X V : Finset Site) (L : ℕ) : Prop :=
  ∃ D : Site → Finset ℕ, (∀ x ∈ X, (D x).card ≤ L) ∧ ∀ x ∈ X, ∀ y ∈ V, common x y ∈ D x

/-- Typical certificate supplied by an integral polynomial vanishing on V. -/
lemma bridges_of_value (f : Site → ℤ) (p : ∀ x ∈ X, f x ≠ 0)
    (h : ∀ x ∈ X, (f x).natAbs.divisors.card ≤ L)
    (e : ∀ x ∈ X, ∀ y ∈ V, (common x y : ℤ) ∣ f x) : Bridges X V L := by
  refine ⟨fun x => (f x).natAbs.divisors,h,?_⟩
  intro x hx y hy
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (e x hx y hy),
    (Int.natAbs_pos.mpr (p x hx)).ne'⟩

end Fifths

/-! ## Peel -/

namespace Fifths
open Finset

variable {S V X : Finset Site} {H L R M : ℕ}

lemma mem_cross {e : Site × Site} : e ∈ cross X V H ↔
    e.1 ∈ X ∧ e.2 ∈ V ∧ e.2 ≠ e.1 ∧ height e.1 e.2 ≤ H := by
  simp [cross,and_assoc]

lemma reverse_cross (X V : Finset Site) (H : ℕ) :
    (cross V X H).card ≤ (cross X V H).card := by
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  intro e he
  obtain ⟨a,b,n,d⟩ := mem_cross.mp he
  exact mem_cross.mpr ⟨b,a,n.symm,(height_symm _ _).trans_le d⟩

lemma split_arcs (S V : Finset Site) (H : ℕ) :
    (arcs S H).card ≤ (arcs (S \ V) H).card + (arcs V H).card + 2*(cross (S \ V) V H).card := by
  let X := S \ V
  have sub : arcs S H ⊆ (arcs X H ∪ arcs V H) ∪ (cross X V H ∪ cross V X H) := by
    intro e he
    obtain ⟨a,b,n,d⟩ := mem_arcs.mp he
    simp only [mem_union,mem_arcs,mem_cross]
    by_cases x : e.1 ∈ V
    · by_cases y : e.2 ∈ V
      · exact .inl (.inr ⟨x,y,n,d⟩)
      · exact .inr (.inr ⟨x,mem_sdiff.mpr ⟨b,y⟩,n,d⟩)
    · by_cases y : e.2 ∈ V
      · exact .inr (.inl ⟨mem_sdiff.mpr ⟨a,x⟩,y,n,d⟩)
      · exact .inl (.inl ⟨mem_sdiff.mpr ⟨a,x⟩,mem_sdiff.mpr ⟨b,y⟩,n,d⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl (reverse_cross X V H)))))

lemma DivBound.sub (d : DivBound S L) (v : V ⊆ S) : DivBound V L :=
  fun _ a _ b => d _ (v a) _ (v b)

lemma GcdBound.sub (m : GcdBound S M) (v : V ⊆ S) : GcdBound V M :=
  fun _ a _ b => m _ (v a) _ (v b)

def Internal (V : Finset Site) (L : ℕ) : Prop :=
  ∀ H : ℕ, 0 < H → (arcs V H).card ≤ L * V.card * H

lemma peel_bound (c : Cap S) (d : DivBound S L) (v : V ⊆ S)
    (w : Bridges (S \ V) V L) (a : Internal V L)
    (hr : 0 < R) (u : R ≤ H) :
    R * (arcs S H).card ≤ R * (arcs (S \ V) H).card +
      25*H*V.card*R^2*L^2 + 4*H*S.card*L := by
  obtain ⟨D,b,e⟩ := w
  have hp := hr.trans_le u
  have p := mixed (c.sub sdiff_subset) (d.sub v) hp u D b e
  have j := p.trans (Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (card_le_card (show S \ V ⊆ S from sdiff_subset))))
      (Nat.mul_le_mul_left _ (a (2*H) (by omega))))
  have t : R * (arcs V H).card ≤ H * V.card * R^2 * L^2 := by
    calc
      _ ≤ R*(L*V.card*H) := Nat.mul_le_mul_left _ (a H hp)
      _ = H*V.card*R*L := by ring
      _ ≤ _ := by
        have er : R ≤ R^2 := Nat.le_self_pow (by decide) _
        have el : L ≤ L^2 := Nat.le_self_pow (by decide) _
        gcongr
  linarith only [Nat.mul_le_mul_left R (split_arcs S V H),j,t]

end Fifths

/-! ## Merge -/

namespace Fifths
open Finset

/-- A finite certificate. Only the terminal set pays a sieve cost.
The first index records how many pieces are removed before reaching that set. -/
inductive Pieces (M L W : ℕ) : ℕ → Finset Site → Prop
  | done {S} : sieveCost S M ≤ W → Pieces M L W 0 S
  | take {m S V} : V ⊆ S → Bridges (S \ V) V L → Internal V L →
      Pieces M L W m (S \ V) → Pieces M L W (m+1) S

variable {S : Finset Site} {M L W m H R : ℕ}

lemma pieces_bound (pr : Pieces M L W m S) (c : Cap S) (d : DivBound S L)
    (b : GcdBound S M) (hl : 1 ≤ L) (hr : 0 < R) (u : R ≤ H) :
    R * (arcs S H).card ≤ 32*H*W + 4608*H*S.card*R^2*L^2 + 4*H*S.card*L*m := by
  induction pr with
  | @done S w =>
    refine (survivor c d b hl (hr.trans_le u) hr).trans ?_
    rw [mul_add]
    apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ w) le_rfl)
    exact le_of_eq (by ring)
  | @take m S V v w a _ ih =>
    have e := peel_bound c d v w a hr u
    have p := ih (c.sub sdiff_subset) (d.sub sdiff_subset) (b.sub sdiff_subset)
    have q : (S \ V).card + V.card = S.card := card_sdiff_add_card_eq_card v
    have t := Nat.mul_le_mul_right (4*H*L*m) (card_le_card (show S \ V ⊆ S from sdiff_subset))
    have f := congrArg (fun n => 4608*H*n*R^2*L^2) q
    dsimp only at f
    linarith only [e,p,t,f,Nat.zero_le (H*V.card*R^2*L^2)]

/-- All heights, including H < R, and up to R² removed pieces. -/
theorem merge (pr : Pieces M L W m S) (c : Cap S) (d : DivBound S L)
    (b : GcdBound S M) (hl : 1 ≤ L) (hr : 0 < R) (hm : m ≤ R^2) (hp : 0 < H) :
    R * (arcs S H).card ≤ H * (32*W + 4612*S.card*R^2*L^2) := by
  rcases le_total R H with u|u
  · apply (pieces_bound pr c d b hl hr u).trans
    have t := Nat.mul_le_mul_left (4*H*S.card)
      (Nat.mul_le_mul (show L ≤ L^2 from Nat.le_self_pow (by decide) _) hm)
    linarith only [t]
  · apply (Nat.mul_le_mul_left R (directions c hp)).trans
    have t := Nat.mul_le_mul_left (R*H*S.card) u
    have f := Nat.mul_le_mul_left (S.card*H*R^2) (Nat.one_le_pow 2 L hl)
    linarith only [t,f,Nat.zero_le (S.card*H*R^2*L^2),Nat.zero_le (H*W)]

theorem merge_normalized (pr : Pieces M L W m S) (c : Cap S) (d : DivBound S L)
    (b : GcdBound S M) (hl : 1 ≤ L) (hr : 0 < R) (hm : m ≤ R^2)
    (hk : S.card ≤ R^4) (hw : W ≤ L^2*R^6) (hp : 0 < H) :
    (arcs S H).card ≤ 4644 * L^2 * R^5 * H := by
  apply Nat.le_of_mul_le_mul_left _ hr
  apply (merge pr c d b hl hr hm hp).trans
  refine le_trans (Nat.mul_le_mul_left H
    (Nat.add_le_add (Nat.mul_le_mul_left 32 hw)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4612 hk))))) ?_
  exact le_of_eq (by ring)

end Fifths

/-! ## Line -/

namespace Fifths
open Finset

def board (N : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Fin 2 => Icc (0:ℤ) ((N:ℤ)-1)

def MaxCap (N : ℕ) (S : Finset Site) : Prop :=
  S ⊆ board N ∧ Cap S ∧ ∀ T ⊆ board N, S ⊆ T → Cap T → T ⊆ S

variable {N : ℕ} {S : Finset Site} {x y z : Site}

lemma mem_board : x ∈ board N ↔ ∀ i, 0 ≤ x i ∧ x i < N := by
  simp only [board,Fintype.mem_piFinset,mem_Icc]
  exact forall_congr' fun i => by omega

@[simp] lemma card_board (N : ℕ) : (board N).card = N^2 := by
  rw [board,Fintype.card_piFinset_const,Int.card_Icc]
  congr 1
  omega

lemma board_span (a : x ∈ board N) (b : y ∈ board N) : spanSize x y ≤ N := by
  have h (i : Fin 2) : (y i - x i).natAbs ≤ N := by
    have := mem_board.mp a i
    have := mem_board.mp b i
    omega
  exact max_le (h 0) (h 1)

lemma board_gcd (u : S ⊆ board N) : GcdBound S N := by
  intro x hx y hy
  by_cases e : y = x
  · simp [e,common]
  exact (common_le e).trans (board_span (u hx) (u hy))

lemma blocked (m : MaxCap N S) (b : z ∈ board N) (hz : z ∉ S) :
    ∃ x ∈ S, ∃ y ∈ S, y ≠ x ∧ det x y z = 0 := by
  by_contra! h
  apply hz
  apply m.2.2 (insert z S) (insert_subset b m.1) (subset_insert _ _) _ (mem_insert_self ..)
  intro x h1 y h2 w h3 ne n d
  rcases mem_insert.mp h1 with rfl|hx
  · have fy := (mem_insert.mp h2).resolve_left ne
    have fw := (mem_insert.mp h3).resolve_left n
    rw [show det x y w = det y w x by unfold det; ring]
    exact h y fy w fw d
  rcases mem_insert.mp h2 with rfl|hy
  · have fw := (mem_insert.mp h3).resolve_left d
    rw [show det x y w = -det x w y by unfold det; ring]
    exact neg_ne_zero.mpr (h x hx w fw n)
  rcases mem_insert.mp h3 with rfl|hw
  · exact h x hx y hy ne
  exact m.2.1 x hx y hy w hw ne n d

def along (t : ℤ) (e : Site × Site) : Site :=
  fun i => e.1 i + t * step e.1 e.2 i

lemma lattice_line (ne : y ≠ x) (h : det x y z = 0) :
    ∃ t : ℤ, z = along t (x,y) := by
  let A := Int.gcdA (y 0-x 0) (y 1-x 1)
  let B := Int.gcdB (y 0-x 0) (y 1-x 1)
  have e : (common x y:ℤ) = (y 0-x 0)*A + (y 1-x 1)*B := Int.gcd_eq_gcd_ab _ _
  let t := A*(z 0-x 0) + B*(z 1-x 1)
  refine ⟨t,?_⟩
  funext i
  change z i = x i + t * step x y i
  rw [add_comm,← sub_eq_iff_eq_add]
  apply mul_left_cancel₀ (show (common x y:ℤ) ≠ 0 by exact_mod_cast (common_pos ne).ne')
  rw [mul_left_comm _ t,step_mul,e]
  unfold t
  unfold det at h
  have : i=0 ∨ i=1 := by omega
  rcases this with rfl|rfl
  · linarith only [congrArg (fun v : ℤ => B*v) h]
  · linarith only [congrArg (fun v : ℤ => A*v) h]

lemma along_bound (ne : y ≠ x) {t : ℤ} (a : x ∈ board N)
    (b : along t (x,y) ∈ board N) : height x y * t.natAbs ≤ N := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, (y i - x i).natAbs = spanSize x y := by
    rcases le_total (y 0 - x 0).natAbs (y 1 - x 1).natAbs with h|h
    · exact ⟨1,(max_eq_right h).symm⟩
    · exact ⟨0,(max_eq_left h).symm⟩
  have f : (step x y i).natAbs = height x y := by
    apply Nat.eq_of_mul_eq_mul_left (common_pos ne)
    rw [height_span,← Int.natAbs_natCast (common x y),← Int.natAbs_mul,step_mul,hi]
  have d := (delta_le _ _ i).trans (board_span a b)
  simpa only [along,add_sub_cancel_left,Int.natAbs_mul,f,mul_comm] using d

end Fifths

/-! ## Cover -/

namespace Fifths
open Finset

variable {N C l R L W m : ℕ} {S : Finset Site}

def hits (S : Finset Site) (N i : ℕ) : Finset Site :=
  let A := arcs S (N/(i+1))
  A.image (along (i+1:ℕ)) ∪ A.image (along (-(i+1:ℕ):ℤ))

lemma cover (m : MaxCap N S) :
    board N ⊆ S ∪ (range N).biUnion (hits S N) := by
  intro z hz
  by_cases u : z ∈ S
  · exact mem_union_left _ u
  obtain ⟨x,hx,y,hy,ne,h⟩ := blocked m hz u
  obtain ⟨t,rfl⟩ := lattice_line ne h
  have d := along_bound ne (m.1 hx) hz
  have p : 0 < t.natAbs := by
    apply Int.natAbs_pos.mpr
    intro e
    apply u
    rw [e,show along 0 (x,y) = x from funext fun i => by simp [along]]
    exact hx
  have l := (Nat.le_mul_of_pos_left t.natAbs (height_pos ne)).trans d
  have k : t.natAbs-1+1 = t.natAbs := by omega
  have a : (x,y) ∈ arcs S (N/t.natAbs) :=
    mem_arcs.mpr ⟨hx,hy,ne,(Nat.le_div_iff_mul_le p).mpr d⟩
  refine mem_union_right _ (mem_biUnion.mpr ⟨t.natAbs-1,mem_range.mpr (by omega),?_⟩)
  simp only [hits,k]
  rcases Int.natAbs_eq t with e|e
  · exact mem_union_left _ (mem_image.mpr ⟨_,a,congrArg (fun v => along v (x,y)) e.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,a,congrArg (fun v => along v (x,y)) e.symm⟩)

lemma cover_count (m : MaxCap N S) :
    N^2 ≤ S.card + 2 * ∑ i ∈ range N, (arcs S (N/(i+1))).card := by
  have a := (card_le_card (cover m)).trans (card_union_le ..)
  rw [card_board] at a
  apply a.trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  rw [mul_sum]
  refine sum_le_sum fun i _ => (card_union_le ..).trans ?_
  rw [two_mul]
  exact Nat.add_le_add card_image_le card_image_le

lemma block_sum (N l : ℕ) :
    ∑ i ∈ range (2^l), N/(i+1) ≤ (l+1)*N := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ,mul_two,sum_range_add]
    have s : ∑ i ∈ range (2^l), N/(2^l+i+1) ≤ N := by
      calc
        _ ≤ ∑ _ ∈ range (2^l), N/(2^l) :=
          sum_le_sum fun i _ => Nat.div_le_div_left (by omega) (by positivity)
        _ = 2^l * (N/2^l) := by simp
        _ ≤ N := Nat.mul_div_le _ _
    exact (Nat.add_le_add ih s).trans (le_of_eq (by ring))

lemma coarse (m : MaxCap N S) (p : 0 < N) : N ≤ S.card + 2*S.card^2 := by
  apply Nat.le_of_mul_le_mul_left _ p
  rw [← sq]
  apply (cover_count m).trans
  have b : ∑ i ∈ range N, (arcs S (N/(i+1))).card ≤ ∑ _ ∈ range N, S.card^2 := by
    apply sum_le_sum
    intro i _
    exact (card_filter_le ..).trans (by rw [card_product,sq])
  simp at b
  linarith only [Nat.le_mul_of_pos_left S.card p,b]

lemma grid_bound (m : MaxCap N S) (p : 0 < N) (t : N ≤ 2^l)
    (h : ∀ H : ℕ, 0 < H → (arcs S H).card ≤ C * H) :
    N ≤ S.card + 2 * C * (l+1) := by
  apply Nat.le_of_mul_le_mul_left _ p
  rw [← sq]
  apply (cover_count m).trans
  have b : ∑ i ∈ range N, (arcs S (N/(i+1))).card ≤ C*((l+1)*N) := by
    apply le_trans _ (Nat.mul_le_mul_left _ (block_sum N l))
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono t) (by intros; omega))
    exact sum_le_sum fun i hi => h _ (Nat.div_pos (mem_range.mp hi) (by omega))
  linarith only [b,Nat.le_mul_of_pos_left S.card p]

theorem grid_normalized (a : MaxCap N S) (p : 0 < N) (t : N ≤ 2^l)
    (pr : Pieces N L W m S) (d : DivBound S L) (hl : 1 ≤ L)
    (hr : 0 < R) (hm : m ≤ R^2) (hk : S.card ≤ R^4) (hw : W ≤ L^2*R^6) :
    N ≤ S.card + 9288 * L^2 * R^5 * (l+1) := by
  apply (grid_bound a p t (fun _ hp =>
    merge_normalized pr a.2.1 d (board_gcd a.1) hl hr hm hk hw hp)).trans
  exact le_of_eq (by ring)

end Fifths
