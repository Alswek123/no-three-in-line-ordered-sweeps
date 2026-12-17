import CubeFrame
import CubeFiber

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

abbrev cell (S : Board) (a : V) := box S base a
abbrev strip (S : Board) (d : J) (a : V) := box S (fun q => z d (base q)) (z d a)
def rest (S : Board) (d : J) (a : V) := (strip S d a).filter (fun q => base q ≠ a)
abbrev subcell (S : Board) (p : Pt) := box (cell S (base p)) mid (mid p)
abbrev site (S : Board) (d : J) (a : V) (x : F) := box (cell S a) (fun q => B (Z d q)) x
abbrev cluster (S : Board) (d : J) (p : Pt) := site S d (base p) (B (Z d p))
abbrev deep (S : Board) (d : J) (p : Pt) :=
  box (subcell S p) (fun q => z d (high q)) (z d (high p))

theorem in_rest :
    q ∈ rest S d a ↔ q ∈ S ∧ z d (base q) = z d a ∧ base q ≠ a := by
  simp [rest,strip,and_assoc]
theorem rest_ne (h : q ∈ rest S d a) : u d (base q) ≠ u d a :=
  fun e => (in_rest.mp h).2.2 (zu (in_rest.mp h).2.1 e)
theorem in_cluster :
    q ∈ cluster S d p ↔ q ∈ cell S (base p) ∧ z d (mid q) = z d (mid p) := by
  rw [cluster,site,in_box]
  exact and_congr_right fun h => eq_mid d (in_box.mp h).2

theorem on_line (h : z d b = z d a) : strip S d b = strip S d a := by
  unfold strip
  rw [h]
theorem in_strip (h : p ∈ cell S b) (e : z d b = z d a) : p ∈ strip S d a :=
  in_box.mpr ⟨(in_box.mp h).1,(congrArg (z d) (in_box.mp h).2).trans e⟩
theorem strip_add (S : Board) (d : J) (a : V) :
    (cell S a).card + (rest S d a).card = (strip S d a).card := by
  have e : cell S a = box (strip S d a) base a := by
    ext p
    simp only [cell,strip,in_box]
    exact ⟨fun h => ⟨⟨h.1,congrArg (z d) h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [e]
  exact filter_card_add_filter_neg_card_eq_card (s:=strip S d a) (fun q => base q = a)

theorem total (S : Board) (a : V) :
    (cell S a).card + ∑ d, (rest S d a).card = S.card := by
  let s := S.filter (fun p => base p ≠ a)
  have e (d : J) : rest S d a = box s (fun p => z d (base p)) (z d a) := by
    ext p
    simp only [in_rest,in_box,s,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
  simp_rw [e]
  rw [line_sum (s:=s) (f:=fun p d => z d (base p)) (v:=fun d => z d a)
    (fun p h => unique_dir (mem_filter.mp h).2)]
  exact filter_card_add_filter_neg_card_eq_card (s:=S) (fun q => base q = a)

theorem pencil (S : Board) (f : Pt → V) (a : V) :
    (∑ d, (box S (fun p => z d (f p)) (z d a)).card) =
      S.card + 3 * (box S f a).card := by
  have each (p : Pt) : (∑ d, if z d (f p) = z d a then 1 else 0 : ℕ) =
      1 + 3*(if f p = a then 1 else 0) := by
    by_cases h : f p = a
    · simp [h,jCard]
    obtain ⟨d,hd,hu⟩ := unique_dir h
    have e (j : J) : z j (f p) = z j a ↔ j = d := ⟨hu j,fun x => x.symm ▸ hd⟩
    simp [e,h]
  have g := sum_congr (rfl : S = S) (fun p _ => each p)
  rw [sum_comm] at g
  simpa only [sum_add_distrib,← mul_sum,box,sum_boole,Nat.cast_id,sum_const,smul_eq_mul,mul_one] using g

theorem sum_cluster (S : Board) (p : Pt) :
    (∑ d, (cluster S d p).card) = (cell S (base p)).card + 3 * (subcell S p).card := by
  have e (d : J) : cluster S d p =
      box (cell S (base p)) (fun q => z d (mid q)) (z d (mid p)) := by
    ext q
    rw [in_cluster]
    simp only [in_box]
  simp_rw [e]
  exact pencil _ _ _

theorem sum_deep (S : Board) (p : Pt) :
    (∑ d, (deep S d p).card) = (subcell S p).card +
      3 * (box (subcell S p) high (high p)).card := pencil _ _ _

def Peak (S : Board) (a : V) : Prop := ∀ b, (cell S b).card ≤ (cell S a).card

theorem peak_exists (S : Board) : ∃ a, Peak S a := by
  obtain ⟨a,_,h⟩ := exists_max_image univ (fun v => (cell S v).card) univ_nonempty
  exact ⟨a,fun b => h _ (mem_univ b)⟩
theorem peak_big (h : Peak S a) (n : 21 ≤ S.card) : 3 ≤ (cell S a).card := by
  have g := box_bound (s:=S) (f:=base) h
  rw [Fintype.card_prod,fCard] at g
  omega

theorem strip_cut (S : Board) (d : J) (a : V) (b : V) (e : z d b = z d a) :
    box (strip S d a) (fun p => u d (base p)) (u d b) = cell S b := by
  ext p
  simp only [in_box,strip,cell]
  exact ⟨fun h => ⟨h.1.1,zu (h.1.2.trans e.symm) h.2⟩,
    fun h => ⟨⟨h.1,(congrArg (z d) h.2).trans e⟩,congrArg (u d) h.2⟩⟩
theorem strip_bound {n : ℕ} (h : ∀ v, (cell S v).card ≤ n) (d : J) (a : V) :
    (strip S d a).card ≤ 3*n := by
  rw [← fCard]
  apply box_bound (f:=fun p => u d (base p))
  intro i
  by_cases e : (box (strip S d a) (fun p => u d (base p)) i).Nonempty
  · obtain ⟨p,hp⟩ := e
    obtain ⟨h₁,rfl⟩ := in_box.mp hp
    rw [strip_cut S _ _ _ (in_box.mp h₁).2]
    exact h _
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
    exact Nat.zero_le _

end Cube27
