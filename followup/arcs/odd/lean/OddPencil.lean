import OddRank

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

/-- A pencil coordinate shared by the graph lines. All pairwise
intersections have their first coordinate in the set A. -/
structure Pencil (ι K : Type*) [Fintype ι] [Field K] where
  L : Graphs ι K
  A : Finset K
  count : A.card + 1 = Fintype.card ι
  meet : ∀ {i j}, i ≠ j → ∃ a ∈ A, (L.line i).eval a = (L.line j).eval a

def sepPoly (A : Finset K) : K[X] := ∏ a ∈ A,(X-C a)

theorem sep_ne (A : Finset K) : sepPoly A ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

theorem sep_deg (A : Finset K) : (sepPoly A).natDegree = A.card := by
  unfold sepPoly
  rw [natDegree_prod _ _ (by exact fun _ _ => X_sub_C_ne_zero _)]
  simp

theorem sep_eval (A : Finset K) (a : K) : (sepPoly A).eval a ≠ 0 ↔ a ∉ A := by
  simp only [sepPoly,eval_prod,eval_sub,eval_X,eval_C,prod_ne_zero_iff,sub_ne_zero]
  exact ⟨fun h hn => h a hn rfl,fun h b hb e => h (e.symm ▸ hb)⟩

theorem sep_dvd {p : K[X]} {A : Finset K} (h : ∀ a ∈ A,p.eval a = 0) :
    sepPoly A ∣ p := by
  refine prod_dvd_of_coprime ?_ (fun a ha => dvd_iff_isRoot.mpr (h a ha))
  exact fun _ _ _ _ ne => isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))

theorem sep_pop {A : Finset K} {a : K} (ha : a ∈ A) :
    sepPoly A = (X-C a)*sepPoly (A.erase a) :=
  (mul_prod_erase A (fun b => X-C b) ha).symm

theorem root_coprime {p : K[X]} {a : K} (h : p.eval a ≠ 0) :
    IsCoprime (X-C a) p := by
  obtain ⟨w,hw⟩ := X_sub_C_dvd_sub_C_eval (a:=a) (p:=p)
  have e : C ((p.eval a)⁻¹) * C (p.eval a) = 1 := by
    rw [← map_mul,inv_mul_cancel₀ h,map_one]
  refine ⟨-C ((p.eval a)⁻¹)*w,C ((p.eval a)⁻¹),?_⟩
  linear_combination C ((p.eval a)⁻¹) * hw + e

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

def val (i : ι) (a : K) := (P.L.line i).eval a

def linesAt (a y : K) : Finset ι := univ.filter (fun i => P.val i a = y)

theorem at_mem {a y : K} {i : ι} :
    i ∈ P.linesAt a y ↔ P.val i a = y := by simp [linesAt]

def single (i : ι) : Finset K := P.A.filter (fun a => (P.linesAt a (P.val i a)).card = 1)

def T (i : ι) := sepPoly (P.single i)

def H (i : ι) := ∏ j ∈ univ.erase i,(P.L.line i - P.L.line j)

theorem single_iff {i : ι} {a : K} (ha : a ∈ P.A) :
    a ∈ P.single i ↔ (P.linesAt a (P.val i a)).card = 1 := by simp [single,ha]

theorem group_pos (i : ι) (a : K) : 1 ≤ (P.linesAt a (P.val i a)).card :=
  card_pos.mpr ⟨i,P.at_mem.mpr rfl⟩

theorem two {i j : ι} (h : i ≠ j) {a : K} (ha : P.val i a = P.val j a) :
    2 ≤ (P.linesAt a (P.val i a)).card := by
  have hs : ({i,j} : Finset ι) ⊆ P.linesAt a (P.val i a) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h'
    · exact P.at_mem.mpr rfl
    · rw [mem_singleton.mp h']; exact P.at_mem.mpr ha.symm
  simpa [h] using card_le_card hs

theorem exists_D (i : ι) : ∃ d, P.H i * P.T i = sepPoly P.A * d := by
  apply sep_dvd
  intro a ha
  rw [eval_mul]
  by_cases h : a ∈ P.single i
  · have := not_not.mp (mt ((sep_eval (P.single i) a).mp) (not_not.mpr h))
    exact mul_eq_zero_of_right _ this
  have hm := (P.single_iff (i:=i) ha).not.mp h
  have hg : ∃ j ∈ P.linesAt a (P.val i a), j ≠ i := by
    by_contra! hn
    have hc : P.linesAt a (P.val i a) = {i} := by
      ext j
      exact ⟨fun hj => mem_singleton.mpr (hn j hj),by simp [P.at_mem]; rintro rfl; rfl⟩
    simp [hc] at hm
  obtain ⟨j,hj,ne⟩ := hg
  apply mul_eq_zero_of_left
  rw [H,eval_prod]
  apply prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ j⟩)
  rw [eval_sub]
  exact sub_eq_zero.mpr (P.at_mem.mp hj).symm

def D (i : ι) := (P.exists_D i).choose

theorem identity (i : ι) : P.H i * P.T i = sepPoly P.A * P.D i := (P.exists_D i).choose_spec

theorem H_ne (i : ι) : P.H i ≠ 0 := P.L.res_nonzero _ i (by simp)

theorem T_ne (i : ι) : P.T i ≠ 0 := sep_ne _

theorem D_ne (i : ι) : P.D i ≠ 0 := by
  intro h
  have e := P.identity i
  rw [h,mul_zero] at e
  exact mul_ne_zero (P.H_ne i) (P.T_ne i) e

theorem D_deg (i : ι) : (P.D i).natDegree = (P.single i).card := by
  have deg : (P.H i).natDegree = P.A.card := by
    rw [H,P.L.res_deg (univ.erase i) i (by simp), card_erase_of_mem (mem_univ i),
      card_univ,← P.count]
    omega
  have h := congrArg natDegree (P.identity i)
  rw [natDegree_mul (P.H_ne i) (P.T_ne i), natDegree_mul (sep_ne _) (P.D_ne i),
    deg,sep_deg,T,sep_deg] at h
  omega

def data : Data ι K where
  L := P.L
  T := P.T
  D := P.D
  h i := (P.single i).card
  hT i := (sep_deg (P.single i)).le
  hD i := (P.D_deg i).le
  Tn := P.T_ne
  Dn := P.D_ne

theorem T_good {a : K} (ha : a ∈ P.A) {i : ι}
    (hs : 2 ≤ (P.linesAt a (P.val i a)).card) : (P.T i).eval a ≠ 0 := by
  rw [T,sep_eval,P.single_iff ha]
  omega

end Pencil
end OddSecants
