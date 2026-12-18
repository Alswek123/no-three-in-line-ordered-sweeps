import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Prod

/-! ## Site -/

namespace Fifths
open Finset
abbrev Site := Fin 2 → ℤ

def det (x y z : Site) : ℤ :=
  (y 0-x 0)*(z 1-x 1) - (y 1-x 1)*(z 0-x 0)

def Cap (S : Finset Site) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, y ≠ x → z ≠ x → z ≠ y → det x y z ≠ 0

lemma Cap.sub {S T : Finset Site} (c : Cap S) (s : T ⊆ S) : Cap T :=
  fun x hx y hy z hz => c x (s hx) y (s hy) z (s hz)

-- Elementary integer height lemmas shared with the curve-energy development.
def common (x y : Site) := Nat.gcd (y 0 - x 0).natAbs (y 1 - x 1).natAbs
def spanSize (x y : Site) := max (y 0 - x 0).natAbs (y 1 - x 1).natAbs
def height (x y : Site) := spanSize x y / common x y
def step (x y : Site) (i : Fin 2) := (y i - x i) / (common x y:ℤ)

variable {x y : Site}

lemma height_symm (x y : Site) : height x y = height y x := by
  unfold height spanSize common
  rw [← Int.natAbs_neg (y 0-x 0),← Int.natAbs_neg (y 1-x 1),neg_sub,neg_sub]

@[simp] lemma height_self (x : Site) : height x x = 0 := by simp [height,spanSize]

lemma common_dvd (x y : Site) (i : Fin 2) : common x y ∣ (y i - x i).natAbs := by
  have : i=0 ∨ i=1 := by omega
  rcases this with rfl|rfl
  · exact Nat.gcd_dvd_left _ _
  · exact Nat.gcd_dvd_right _ _

lemma step_mul (x y : Site) (i : Fin 2) :
    (common x y:ℤ) * step x y i = y i - x i :=
  Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (common_dvd x y i))

lemma delta_le (x y : Site) (i : Fin 2) : (y i - x i).natAbs ≤ spanSize x y := by
  have : i=0 ∨ i=1 := by omega
  rcases this with rfl|rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma some_delta (ne : y ≠ x) : ∃ i, 0 < (y i - x i).natAbs := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  exact ⟨i,Int.natAbs_pos.mpr (sub_ne_zero.mpr h)⟩

lemma common_pos (ne : y ≠ x) : 0 < common x y := by
  obtain ⟨i,h⟩ := some_delta ne
  exact Nat.pos_of_dvd_of_pos (common_dvd x y i) h

lemma common_le (ne : y ≠ x) : common x y ≤ spanSize x y := by
  obtain ⟨i,h⟩ := some_delta ne
  exact (Nat.le_of_dvd h (common_dvd x y i)).trans (delta_le _ _ _)

lemma height_pos (ne : y ≠ x) : 0 < height x y :=
  Nat.div_pos (common_le ne) (common_pos ne)

lemma step_le (ne : y ≠ x) (i : Fin 2) : (step x y i).natAbs ≤ height x y := by
  apply (Nat.le_div_iff_mul_le (common_pos ne)).mpr
  rw [Nat.mul_comm,← Int.natAbs_natCast (common x y),← Int.natAbs_mul,step_mul]
  exact delta_le _ _ _


end Fifths

/-! ## Directions -/

namespace Fifths
open Finset

variable {S : Finset Site} {x y z : Site} {g H : ℕ}

def arcs (S : Finset Site) (H : ℕ) :=
  (S ×ˢ S).filter fun e => e.2 ≠ e.1 ∧ height e.1 e.2 ≤ H

lemma mem_arcs {e : Site × Site} :
    e ∈ arcs S H ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.2 ≠ e.1 ∧ height e.1 e.2 ≤ H := by
  simp [arcs,and_assoc]

lemma height_span (x y : Site) : common x y * height x y = spanSize x y := by
  apply Nat.mul_div_cancel'
  unfold spanSize
  rcases le_total (y 0 - x 0).natAbs (y 1 - x 1).natAbs with a|a
  · rw [max_eq_right a]; exact common_dvd _ _ 1
  · rw [max_eq_left a]; exact common_dvd _ _ 0

lemma height_of_span (p : 0 < g) (d : g ∣ common x y)
    (s : spanSize x y ≤ g*H) (ne : y ≠ x) : height x y ≤ H := by
  apply Nat.le_of_mul_le_mul_left _ p
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd (common_pos ne) d)).trans
    ((height_span _ _).le.trans s)

def res (g : ℕ) (x : Site) := (x 0 % (g:ℤ),x 1 % (g:ℤ))

lemma res_iff : res g x = res g y ↔ g ∣ common x y := by
  rw [common,Nat.dvd_gcd_iff,← Int.natCast_dvd,← Int.natCast_dvd,← Int.modEq_iff_dvd,
    ← Int.modEq_iff_dvd]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

lemma res_dvd (e : res g x = res g y) (i : Fin 2) : (g:ℤ) ∣ y i - x i :=
  Int.natCast_dvd.mpr (dvd_trans (res_iff.mp e) (common_dvd _ _ i))

lemma step_det (e : step x y 0 = step x z 0) (f : step x y 1 = step x z 1) :
    det x y z = 0 := by
  unfold det
  rw [← step_mul x y 0,← step_mul x y 1,← step_mul x z 0,← step_mul x z 1,e,f]
  ring

/-- A directed secant is determined by its pivot and its primitive vector. -/
theorem directions (c : Cap S) (hp : 1 ≤ H) : (arcs S H).card ≤ 9 * S.card * H^2 := by
  let I := Icc (-(H:ℤ)) (H:ℤ)
  have sz : I.card ≤ 3*H := by unfold I; rw [Int.card_Icc]; omega
  let u (e : Site × Site) := (e.1,step e.1 e.2 0,step e.1 e.2 1)
  have t : (arcs S H).card ≤ (S ×ˢ (I ×ˢ I)).card := by
    apply card_le_card_of_injOn u
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,_,ne,d⟩ := mem_arcs.mp h
      have v (i) : step x y i ∈ I := by
        have b : (step x y i).natAbs ≤ H := (step_le ne _).trans d
        exact mem_Icc.mpr (by omega)
      exact mem_product.mpr ⟨hx,mem_product.mpr ⟨v 0,v 1⟩⟩
    · rintro ⟨x,y⟩ h ⟨a,z⟩ j e
      simp only [u,Prod.mk.injEq] at e
      obtain ⟨rfl,e,f⟩ := e
      obtain ⟨hx,hy,ne,_⟩ := mem_arcs.mp h
      obtain ⟨_,hz,nz,_⟩ := mem_arcs.mp j
      by_cases d : z = y
      · rw [d]
      exact (c x hx y hy z hz ne nz d (step_det e f)).elim
  rw [card_product,card_product] at t
  refine t.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul sz sz)).trans ?_)
  exact le_of_eq (by ring)

end Fifths

/-! ## Tile -/

namespace Fifths
open Finset

abbrev Shift := Fin 2 × Fin 2
abbrev Label := (ℤ × ℤ) × ℤ × ℤ

def tile (m : ℕ) (s : Fin 2) (x : ℤ) := (x / (m:ℤ) + s.val) / 2

def key (g H : ℕ) (s : Shift) (x : Site) : Label :=
  (res g x, tile (g*H) s.1 (x 0),tile (g*H) s.2 (x 1))

variable {m g H : ℕ} {s : Shift} {x y : Site}

lemma tile_meet (p : 0 < m) {a b : ℤ} (h : (b-a).natAbs ≤ m) :
    ∃ s, tile m s a = tile m s b := by
  have hp : 0 < (m:ℤ) := by omega
  have e (u v : ℤ) (e : u-v ≤ m) : u / (m:ℤ) ≤ v / (m:ℤ) + 1 := by
    rw [Int.ediv_le_iff_le_mul hp]
    linarith only [e,Int.lt_ediv_add_one_mul_self v hp]
  have i := e a b (by omega)
  have j := e b a (by omega)
  by_cases f : tile m 0 a = tile m 0 b
  · exact ⟨0,f⟩
  refine ⟨1,?_⟩
  norm_num [tile] at f ⊢
  omega

lemma tile_dist (p : 0 < m) {a b : ℤ} {w : Fin 2} (e : tile m w a = tile m w b) :
    (b-a).natAbs ≤ 2*m := by
  have hp : 0 < (m:ℤ) := by omega
  have t (u v : ℤ) (h : tile m w u = tile m w v) : u - v ≤ 2*(m:ℤ) := by
    unfold tile at h
    have d : u / (m:ℤ) ≤ v / (m:ℤ) + 1 := by omega
    linarith only [Int.ediv_mul_le v hp.ne',Int.lt_ediv_add_one_mul_self u hp,
      mul_le_mul_of_nonneg_right d hp.le]
  have i := t a b e
  have j := t b a e.symm
  omega

/-- Four partitions cover all target arcs at their exact common divisor. -/
lemma keys_meet (p : 0 < g) (q : 0 < H) (e : common x y = g) (d : height x y ≤ H) :
    ∃ s, key g H s x = key g H s y := by
  have t (i) : (y i - x i).natAbs ≤ g*H := by
    apply (delta_le _ _ _).trans
    rw [← height_span,e]
    exact Nat.mul_le_mul_left _ d
  obtain ⟨a,ha⟩ := tile_meet (Nat.mul_pos p q) (t 0)
  obtain ⟨b,hb⟩ := tile_meet (Nat.mul_pos p q) (t 1)
  exact ⟨(a,b),Prod.ext (res_iff.mpr (dvd_of_eq e.symm)) (Prod.ext ha hb)⟩

lemma keys_res (e : key g H s x = key g H s y) : res g x = res g y :=
  congrArg Prod.fst e

lemma keys_span (p : 0 < g) (q : 0 < H) (e : key g H s x = key g H s y) :
    spanSize x y ≤ g * (2*H) := by
  have h := Nat.mul_pos p q
  rw [show g*(2*H)=2*(g*H) by ring]
  exact max_le (tile_dist h (congrArg (fun z : Label => z.2.1) e))
    (tile_dist h (congrArg (fun z : Label => z.2.2) e))

lemma keys_height (p : 0 < g) (q : 0 < H) (e : key g H s x = key g H s y)
    (ne : y ≠ x) : height x y ≤ 2*H :=
  height_of_span p (res_iff.mp (keys_res e)) (keys_span p q e) ne

end Fifths

/-! ## Group -/

namespace Fifths
open Finset

variable {α β γ : Type} [DecidableEq β]

def part (S : Finset α) (f : α → β) (j : β) := S.filter (fun x => f x = j)

@[simp] lemma mem_part {S : Finset α} {f : α → β} {j : β} {x : α} :
    x ∈ part S f j ↔ x ∈ S ∧ f x = j := mem_filter

lemma part_sub (S : Finset α) (f : α → β) (j : β) : part S f j ⊆ S :=
  filter_subset _ _

lemma sum_part (S : Finset α) (f : α → β) (w : α → ℕ) :
    ∑ j ∈ S.image f, ∑ x ∈ part S f j, w x = ∑ x ∈ S, w x :=
  sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem _ hx) _

lemma sum_part_card (S : Finset α) (f : α → β) :
    ∑ j ∈ S.image f, (part S f j).card = S.card := by
  simpa using sum_part S f (fun _ => 1)

/-- Splitting a pair count into disjoint packets. -/
lemma pair_partition (S T : Finset α) (f : α → β)
    (R : α → α → Prop) [DecidableRel R] :
    (∑ j ∈ S.image f,
      (((part S f j) ×ˢ (part T f j)).filter (fun p => R p.1 p.2)).card) =
    ((S ×ˢ T).filter (fun p => f p.1 = f p.2 ∧ R p.1 p.2)).card := by
  let D := (S ×ˢ T).filter (fun p => f p.1 = f p.2 ∧ R p.1 p.2)
  have c : ∑ j ∈ S.image f, (D.filter (fun p => f p.1 = j)).card = D.card := by
    rw [sum_card_fiberwise_eq_card_filter D _ (fun p => f p.1)]
    congr 1
    exact filter_true_of_mem fun p hp =>
      mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1
  refine Eq.trans ?_ c
  refine sum_congr rfl fun j _ => ?_
  congr 1
  ext p
  simp only [D,mem_product,mem_filter,mem_part]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,e⟩
    exact ⟨⟨⟨a,c⟩,b.trans d.symm,e⟩,b⟩
  · rintro ⟨⟨⟨a,c⟩,b,e⟩,d⟩
    exact ⟨⟨⟨a,d⟩,c,b.symm.trans d⟩,e⟩

/-- Directed off-diagonal pairs in a common class. -/
def collide [DecidableEq α] (C : Finset α) (f : α → β) :=
  (C ×ˢ C).filter fun p => p.2 ≠ p.1 ∧ f p.1 = f p.2

lemma collide_bound [DecidableEq α] (C : Finset α) (f : α → β)
    (M : ℕ) (labels : (C.image f).card ≤ M) (big : 2*M ≤ C.card) :
    C.card^2 ≤ 2*M*(collide C f).card := by
  have a := sum_mul_sq_le_sq_mul_sq (C.image f) (fun _ => (1:ℕ))
    (fun j => (part C f j).card)
  simp only [one_mul,one_pow,sum_part_card,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at a
  have b := pair_partition C C f (fun _ _ => True)
  simp [← sq] at b
  rw [b] at a
  let D := (C ×ˢ C).filter (fun p => f p.1 = f p.2)
  have d : D.card = (collide C f).card + C.card := by
    have e := filter_card_add_filter_neg_card_eq_card (s := D) (fun p => p.2 ≠ p.1)
    have c : D.filter (fun p => p.2 ≠ p.1) = collide C f := by
      ext p
      simp [D,collide,and_assoc,and_comm,and_left_comm]
    have t : D.filter (fun p => ¬p.2 ≠ p.1) = C.diag := by
      ext ⟨x,y⟩
      simp [D]
      aesop
    rwa [c,t,diag_card,eq_comm] at e
  have h := a.trans (Nat.mul_le_mul_right D.card labels)
  rw [d] at h
  nlinarith only [h,Nat.mul_le_mul_right C.card big]

/-- Count finite incidences with a bound on the number of witnesses. -/
lemma count_cover [DecidableEq γ] (I : Finset α) (T : Finset γ) (A : α → Finset γ)
    (sub : ∀ i ∈ I, A i ⊆ T) (m : ℕ)
    (mult : ∀ x ∈ T, (I.filter (fun i => x ∈ A i)).card ≤ m) :
    (∑ i ∈ I, (A i).card) ≤ T.card*m := by
  calc
    _ = ∑ i ∈ I, ∑ x ∈ T, if x ∈ A i then 1 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter,show T.filter (fun x => x ∈ A i) = A i by
        ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => sub i hi h)]
      simp
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [sum_filter,sum_const,nsmul_eq_mul,mul_one] using
        sum_le_sum (s := T) (fun x hx => show (∑ i ∈ I, if x ∈ A i then 1 else 0) ≤ m by
          rw [← sum_filter]; simpa using mult x hx)

end Fifths

/-! ## Collision -/

namespace Fifths
open Finset

def reduce (g : ℕ) (x : Site) : Site := fun i => x i / g

def second (g b : ℕ) (x : Site) := res b (reduce g x)

variable {g H B R b : ℕ} {x y : Site}

lemma refine_dvd (a : res g x = res g y) (e : second g b x = second g b y) :
    g*b ∣ common x y := by
  have d (i) : g*b ∣ (y i-x i).natAbs := by
    have p := res_dvd a i
    have u : (b:ℤ) ∣ y i / g - x i / g := res_dvd (g:=b) (x:=reduce g x) (y:=reduce g y) e i
    rw [← Int.sub_ediv_of_dvd_sub p] at u
    rw [← Int.natCast_dvd,Nat.cast_mul]
    exact (mul_dvd_mul_left (g:ℤ) u).trans (dvd_of_eq (Int.mul_ediv_cancel' p))
  exact Nat.dvd_gcd (d 0) (d 1)

lemma label_count (C : Finset Site) (g : ℕ) (p : 0 < b) :
    (C.image (second g b)).card ≤ b^2 := by
  let I := Icc (0:ℤ) ((b:ℤ)-1)
  have h : I.card = b := by unfold I; rw [Int.card_Icc]; omega
  have a (x : Site) (i) : reduce g x i % (b:ℤ) ∈ I := by
    have u : 0 < (b:ℤ) := by omega
    exact mem_Icc.mpr ⟨Int.emod_nonneg _ u.ne',
      by have := Int.emod_lt_of_pos (reduce g x i) u; omega⟩
  have s : C.image (second g b) ⊆ I ×ˢ I := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨a x 0,a x 1⟩
  simpa only [card_product,h,sq] using card_le_card s

def band (B : ℕ) := Ico B (2*B)

lemma band_card (B : ℕ) : (band B).card = B := by
  rw [band,Nat.card_Ico]
  omega

/-- Every auxiliary modulus in the band gives many distinct ordered pairs. -/
lemma large_cost (C : Finset Site) (g : ℕ) (p : 0 < B) (large : 8*B^2 ≤ C.card) :
    C.card^2 ≤ 8*B * ∑ b ∈ band B, (collide C (second g b)).card := by
  have a (b : ℕ) (hb : b ∈ band B) : C.card^2 ≤ 8*B^2*(collide C (second g b)).card := by
    obtain ⟨l,u⟩ := mem_Ico.mp hb
    have t : 2*b^2 ≤ 8*B^2 := by nlinarith only [Nat.pow_le_pow_left u.le 2]
    exact (collide_bound C _ _ (label_count C g (p.trans_le l)) (t.trans large)).trans
      (Nat.mul_le_mul_right _ t)
  have v := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,band_card,← mul_sum] at v
  apply Nat.le_of_mul_le_mul_left _ p
  exact v.trans_eq (by ring)

def mass (n : ℕ) : ℕ := if 2 ≤ n then n * Nat.sqrt n else 0

lemma packet_cost (C : Finset Site) (g : ℕ) (p : 0 < B) :
    C.offDiag.card ≤ 8*B * mass C.card +
      8*B * ∑ b ∈ band B, (collide C (second g b)).card := by
  by_cases t : 2 ≤ C.card
  · have d : C.offDiag.card ≤ C.card^2 := by rw [offDiag_card,sq]; omega
    rcases le_total (8*B^2) C.card with h|h
    · exact d.trans ((large_cost C g p h).trans (Nat.le_add_left _ _))
    · refine d.trans (le_trans ?_ (Nat.le_add_right _ _))
      rw [mass,if_pos t,sq,mul_left_comm]
      apply Nat.mul_le_mul_left
      have a : Nat.sqrt C.card ≤ 3*B := by
        nlinarith only [Nat.sqrt_le C.card,h,Nat.zero_le (B^2)]
      have u := Nat.lt_succ_sqrt C.card
      have z : 1 ≤ Nat.sqrt C.card := Nat.le_sqrt.mpr (by omega)
      have k : C.card ≤ Nat.sqrt C.card * (Nat.sqrt C.card + 2) := by nlinarith only [u]
      exact k.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
  · have h : C.card = 0 ∨ C.card = 1 := by omega
    rw [offDiag_card]
    rcases h with h|h <;> rw [h] <;> simp

end Fifths

/-! ## Packet -/

namespace Fifths
open Finset

def cost {α : Type} [DecidableEq α] (S : Finset Site) (f : Site → α) :=
  ∑ j ∈ S.image f, mass (part S f j).card

def localMass (n : ℕ) := if 2 ≤ n then Nat.sqrt n else 0

lemma cost_eq {α : Type} [DecidableEq α] (S : Finset Site) (f : Site → α) :
    cost S f = ∑ x ∈ S, localMass (part S f (f x)).card := by
  unfold cost
  refine Eq.trans ?_ (sum_part S f _)
  refine sum_congr rfl fun j _ => ?_
  have e : (∑ x ∈ part S f j, localMass (part S f (f x)).card) =
      ∑ _ ∈ part S f j, localMass (part S f j).card :=
    sum_congr rfl fun _ hx => by rw [(mem_part.mp hx).2]
  rw [e,sum_const,nsmul_eq_mul,Nat.cast_id,mass,localMass]
  split <;> simp

lemma cost_mono {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset Site)
    {f : Site → α} {u : Site → β} (e : ∀ x y, f x = f y → u x = u y) :
    cost S f ≤ cost S u := by
  rw [cost_eq,cost_eq]
  refine sum_le_sum fun x _ => ?_
  have h : (part S f (f x)).card ≤ (part S u (u x)).card :=
    card_le_card fun _ hy => mem_part.mpr ⟨(mem_part.mp hy).1,e _ _ (mem_part.mp hy).2⟩
  unfold localMass
  split
  next a => rw [if_pos (a.trans h)]; exact Nat.sqrt_le_sqrt h
  next => exact Nat.zero_le _

def extra (S : Finset Site) (g H : ℕ) (s : Shift) (b : ℕ) :=
  ((S ×ˢ S).filter fun p =>
    key g H s p.1 = key g H s p.2 ∧ p.2 ≠ p.1 ∧ second g b p.1 = second g b p.2)

lemma packet_sum (S : Finset Site) (g H : ℕ) (s : Shift) {B : ℕ} (p : 0 < B) :
    (collide S (key g H s)).card ≤ 8*B*cost S (res g) +
      8*B * ∑ b ∈ band B, (extra S g H s b).card := by
  let f := key g H s
  let I := S.image f
  let C := part S f
  have a : (collide S f).card = ∑ j ∈ I, (C j).offDiag.card := by
    have e := pair_partition S S f (fun x y => y ≠ x)
    have t (D : Finset Site) : (D ×ˢ D).filter (fun p => p.2 ≠ p.1) = D.offDiag := by
      ext p
      simp [ne_comm,and_assoc]
    have r : ((S ×ˢ S).filter fun p => f p.1 = f p.2 ∧ p.2 ≠ p.1) = collide S f := by
      ext y
      simp [collide,and_comm]
    simp only [t,r] at e
    exact e.symm
  change (collide S f).card ≤ _
  rw [a]
  apply le_trans (sum_le_sum (fun j _ => packet_cost (C j) g p))
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (s := I) (t := band B)]
  refine add_le_add (Nat.mul_le_mul_left _ (cost_mono S (f:=f) (fun _ _ => keys_res)))
    (Nat.mul_le_mul_left _ ?_)
  refine le_of_eq (sum_congr rfl (fun b _ => ?_))
  exact pair_partition S S f (fun x y => y ≠ x ∧ second g b x = second g b y)

end Fifths

/-! ## Extra -/

namespace Fifths
open Finset

def moduli (M : ℕ) := Icc 1 M

def DivBound (S : Finset Site) (L : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, y ≠ x → (common x y).divisors.card ≤ L

def GcdBound (S : Finset Site) (M : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, common x y ≤ M

def sieveCost (S : Finset Site) (M : ℕ) :=
  ∑ g ∈ moduli M, cost S (res g)

variable {S : Finset Site} {g b H B R M L : ℕ} {s : Shift}

lemma extra_info {e : Site × Site} (h : e ∈ extra S g H s b) :
    e.1 ∈ S ∧ e.2 ∈ S ∧ e.2 ≠ e.1 ∧ key g H s e.1 = key g H s e.2 ∧
    g*b ∣ common e.1 e.2 := by
  obtain ⟨a,d,n,c⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp a).1,(mem_product.mp a).2,n,d,refine_dvd (keys_res d) c⟩

lemma extra_short (hg : 0 < g) (hp : 0 < H) (p : 0 < B) (u : H ≤ 2*B*R)
    (hb : b ∈ band B) : extra S g H s b ⊆ arcs S (4*R) := by
  intro e he
  obtain ⟨a,c,n,d,m⟩ := extra_info he
  have l := (mem_Ico.mp hb).1
  refine mem_arcs.mpr ⟨a,c,n,height_of_span (Nat.mul_pos hg (p.trans_le l)) m ?_ n⟩
  calc
    _ ≤ g*(2*H) := keys_span hg hp d
    _ ≤ g*(2*(2*b*R)) := by gcongr; exact u.trans (by gcongr)
    _ = _ := by ring

/-- Both moduli in each counted witness divide the same nonzero gcd. -/
lemma extra_bound (c : Cap S) (d : DivBound S L) (hp : 0 < H) (p : 0 < B)
    (hr : 0 < R) (u : H ≤ 2*B*R) (M : ℕ) (s : Shift) :
    (∑ g ∈ moduli M, ∑ b ∈ band B, (extra S g H s b).card) ≤
      9*S.card*(4*R)^2 * L^2 := by
  let I := (moduli M) ×ˢ (band B)
  let D (i : ℕ × ℕ) := extra S i.1 H s i.2
  rw [← sum_product' (moduli M) (band B) (fun g b => (extra S g H s b).card)]
  refine le_trans (count_cover I (arcs S (4*R)) D ?_ (L^2) ?_)
    (Nat.mul_le_mul_right _ (directions c (by omega)))
  · intro i hi
    obtain ⟨h,hb⟩ := mem_product.mp hi
    exact extra_short (mem_Icc.mp h).1 hp p u hb
  · intro e he
    obtain ⟨hx,hy,ne,_⟩ := mem_arcs.mp he
    let T := (common e.1 e.2).divisors
    have sub : (I.filter fun i => e ∈ D i) ⊆ T ×ˢ T := by
      intro i hi
      obtain ⟨_,_,_,_,w⟩ := extra_info (mem_filter.mp hi).2
      have q := (common_pos ne).ne'
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_of_mul_right_dvd w,q⟩,
        Nat.mem_divisors.mpr ⟨dvd_of_mul_left_dvd w,q⟩⟩
    refine (card_le_card sub).trans ?_
    rw [card_product,← sq]
    exact Nat.pow_le_pow_left (d _ hx _ hy ne) _

end Fifths

/-! ## Survivor -/

namespace Fifths
open Finset

variable {S : Finset Site} {M L H R B : ℕ}

lemma shift_card : Fintype.card Shift = 4 := by
  simp [Shift]

lemma arc_cover (m : GcdBound S M) (hp : 0 < H) :
    (arcs S H).card ≤ ∑ s : Shift, ∑ g ∈ moduli M, (collide S (key g H s)).card := by
  let C (s : Shift) (g : ℕ) := collide S (key g H s)
  have sub : arcs S H ⊆ univ.biUnion (fun s => (moduli M).biUnion (C s)) := by
    intro e he
    obtain ⟨x,y,n,d⟩ := mem_arcs.mp he
    have p := common_pos n
    obtain ⟨s,h⟩ := keys_meet p hp rfl d
    exact mem_biUnion.mpr ⟨s,mem_univ _,mem_biUnion.mpr
      ⟨_,mem_Icc.mpr ⟨p,m _ x _ y⟩,mem_filter.mpr ⟨mem_product.mpr ⟨x,y⟩,n,h⟩⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun s _ => card_biUnion_le))

lemma shift_bound (c : Cap S) (d : DivBound S L) (hp : 0 < H) (p : 0 < B)
    (hr : 0 < R) (u : H ≤ 2*B*R) (M : ℕ) (s : Shift) :
    (∑ g ∈ moduli M, (collide S (key g H s)).card) ≤
      8*B * (sieveCost S M + 9*S.card*(4*R)^2 * L^2) := by
  refine le_trans (sum_le_sum fun g _ => packet_sum S g H s p) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (extra_bound c d hp p hr u M s) _)

lemma choose_band (h : R ≤ H) (p : 0 < R) :
    ∃ B : ℕ, 0 < B ∧ B*R ≤ H ∧ H ≤ 2*B*R := by
  have q := Nat.div_pos h p
  refine ⟨H/R,q,Nat.div_mul_le_self _ _,?_⟩
  have t := Nat.mod_lt H p
  have e := Nat.div_add_mod' H R
  have a : R ≤ H/R * R := Nat.le_mul_of_pos_left _ q
  rw [mul_assoc]
  omega

/-- Second congruence theorem. No regularity or interpolation hypotheses on S. -/
theorem survivor (c : Cap S) (d : DivBound S L) (m : GcdBound S M) (hl : 1 ≤ L)
    (hp : 0 < H) (hr : 0 < R) :
    R * (arcs S H).card ≤ 32*H * (sieveCost S M + 144*S.card*R^2*L^2) := by
  rcases le_total R H with h|h
  · obtain ⟨B,p,b,u⟩ := choose_band h hr
    have v := (arc_cover m hp).trans (sum_le_sum (fun s _ => shift_bound c d hp p hr u M s))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,shift_card] at v
    apply (Nat.mul_le_mul_left R v).trans
    calc
      _ = 32*(B*R) * (sieveCost S M + 144*S.card*R^2*L^2) := by ring
      _ ≤ _ := by gcongr
  · refine (Nat.mul_le_mul_left R (directions c hp)).trans ?_
    calc
      _ = 9*H*(S.card*R*H) := by ring
      _ ≤ 9*H*(S.card*R*R) := by gcongr
      _ ≤ 32*H * (144*S.card*R^2*L^2) := by
        have a := Nat.mul_le_mul_left (S.card*R^2*H) (Nat.one_le_pow 2 L hl)
        nlinarith only [a,Nat.zero_le (S.card*R^2*H)]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end Fifths
