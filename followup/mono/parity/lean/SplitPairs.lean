import SplitCode

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! The source triple may be disjoint from the target. When they
intersect use the common anchor to save two powers of the side length. -/

variable {n B L : ℕ} (E : Encoding n B L) {K W : ℝ}

def unitMenu : Menu := fun _ _ => {(0,1)}

def zone (A : Board) (F : Menu) : Catalog := A.biUnion (marked E F)

theorem zone_card {F : Menu} (bp : 0 < B) (hk : 0 ≤ K) (hw : 0 ≤ W)
    (hf : Light K W F) (A : Board) :
    ((zone E A F).card:ℝ) ≤ A.card*cap n B L K W := by
  apply mul_cover (marked E F) _ (fun x _ => at_point E F x bp hk hw hf)
  intro T ht
  exact mem_biUnion.mp ht

theorem zone_mem {F : Menu} {T A : Board} (ht : T ∈ zone E A F) :
    T ∈ E.triples ∧ ∃ x ∈ A, x ∈ T := by
  obtain ⟨x,ha,hx⟩ := mem_biUnion.mp ht
  obtain ⟨te,tm,_⟩ := mem_filter.mp hx
  exact ⟨te,x,ha,tm⟩

theorem all_src (bp : 0 < B) : (E.triples.card:ℝ) ≤ 384*(n:ℝ)^4*L := by
  have hf : Light 1 1 unitMenu := by
    unfold Light Small unitMenu
    simp
  have sub : E.triples ⊆ zone E E.grid unitMenu := by
    intro T ht
    obtain ⟨s,t⟩ := E.shape T ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    have ha := (E.height T ht).1
    have hb := (E.reduced T ht).1
    have pos : (0:ℝ) < (E.fr T).2 := by exact_mod_cast bp.trans_le ha
    have hv : value (E.fr T) ≤ 1 := by
      rw [value,div_le_iff₀ pos,one_mul]
      exact_mod_cast hb
    have rule : inside (0,1) (value (E.fr T)) := by
      exact ⟨by unfold value; positivity, by simpa only [zero_add] using hv⟩
    exact mem_biUnion.mpr ⟨x,s hx,mem_filter.mpr ⟨ht,hx,(0,1),by simp [unitMenu],rule⟩⟩
  have e : (E.triples.card:ℝ) ≤ ((zone E E.grid unitMenu).card:ℝ) :=
    by exact_mod_cast card_le_card sub
  have hi : (E.grid.card:ℝ) ≤ (n:ℝ)^2 := by
    rw [sq]
    exact_mod_cast E.grid_card
  have k : 1/(B:ℝ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (B:ℝ)^2),one_mul]
    have h : (1:ℝ) ≤ B := by exact_mod_cast bp
    nlinarith
  refine (e.trans (zone_card E bp zero_le_one zero_le_one hf E.grid)).trans ?_
  unfold cap
  refine (mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤
    192*(n:ℝ)^2*L*(1/B^2+1))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left k
    (by positivity : (0:ℝ) ≤ 192*(n:ℝ)^4*L)]

def against (r : ℕ) (A : Board) (F : Menu) (U : Board) : Catalog :=
  ((zone E A F).image (fun T => T ∪ U)).filter (fun S => S.card = r)

def joins (r : ℕ) (A : Board → Board) (F : Board → Menu) : Catalog :=
  E.triples.biUnion (fun U => against E r (A U) (F U) U)

theorem joins_size {r} {F A} {S : Board} (h : S ∈ joins E r A F) : S.card = r := by
  obtain ⟨U,_,hu⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hu).2

theorem joins_mem {r} {F : Board → Menu} {A : Board → Board} {U T : Board}
    (hu : U ∈ E.triples) (ht : T ∈ zone E (A U) (F U)) (hr : (T ∪ U).card = r) :
    T ∪ U ∈ joins E r A F := by
  apply mem_biUnion.mpr
  exact ⟨U,hu,mem_filter.mpr ⟨mem_image.mpr ⟨T,ht,rfl⟩,hr⟩⟩

def charge (n B L : ℕ) (J K W : ℝ) := 384*(n:ℝ)^4*L*(J*cap n B L K W)

theorem joins_card (r : ℕ) {F : Board → Menu} {A : Board → Board} {J : ℝ}
    (bp : 0 < B) (hk : 0 ≤ K) (hw : 0 ≤ W) (hj : 0 ≤ J)
    (hf : ∀ U ∈ E.triples, Light K W (F U))
    (ha : ∀ U ∈ E.triples, ((A U).card:ℝ) ≤ J) :
    ((joins E r A F).card:ℝ) ≤ charge n B L J K W := by
  let f U := against E r (A U) (F U) U
  have sub : ∀ S ∈ joins E r A F, ∃ U ∈ E.triples, S ∈ f U :=
    fun _ hs => mem_biUnion.mp hs
  have nonneg : 0 ≤ cap n B L K W := by unfold cap; positivity
  have cost : ∀ U ∈ E.triples, ((f U).card:ℝ) ≤ J*cap n B L K W := by
    intro U hu
    have small : (f U).card ≤ (zone E (A U) (F U)).card :=
      (card_filter_le _ _).trans card_image_le
    have le : ((f U).card:ℝ) ≤ ((zone E (A U) (F U)).card:ℝ) := by exact_mod_cast small
    exact (le.trans (zone_card E bp hk hw (hf U hu) (A U))).trans
      (mul_le_mul_of_nonneg_right (ha U hu) nonneg)
  exact (mul_cover f sub cost).trans
    (mul_le_mul_of_nonneg_right (all_src E bp) (mul_nonneg hj nonneg))

end Layers
end Reveal
