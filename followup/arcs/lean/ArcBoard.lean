import ArcAxes

/-! Four families of integer lines and the modular graph. -/
noncomputable section
open Finset
namespace ArcLift

abbrev Point := ℕ × ℕ
abbrev Board := Finset Point

def form (s : ℤ) (v : Point) : ℤ := v.2 - s*(v.1:ℤ)

structure Four (n : ℕ) (S : Board) : Prop where
  left : ∀ v ∈ S, v.1 < n
  right : ∀ v ∈ S, v.2 < n
  column : CapTwo S Prod.fst
  row : CapTwo S Prod.snd
  diff : CapTwo S (form 1)
  add : CapTwo S (form (-1))

def col (p : ℕ) : Point → ZMod p := residue p Prod.fst
def row (p : ℕ) : Point → ZMod p := residue p Prod.snd

structure Graph (S : Board) (p : ℕ) [Fact p.Prime] (y : ZMod p → ZMod p) : Prop where
  onGraph : ∀ v ∈ S, row p v = y (col p v)
  inj : Set.InjOn y (S.image (col p))
  simple : Simple y (S.image (col p))

def intercept (p n : ℕ) (s : ℤ) :=
  translate p (((s:ℝ)-1)*((n:ℝ)-1)/2)

def bill (p n : ℕ) (s : ℤ) (v : Point) :=
  48*(intercept p n s (form s v))^2+4

def load (p : ℕ) (S : Board) (i : ZMod p) : ℝ :=
  (fiber S (col p) i).card

def costAt (p n : ℕ) (S : Board) (s : ℤ) (i : ZMod p) : ℝ :=
  ∑ v ∈ fiber S (col p) i, bill p n s v

variable {p n : ℕ} [Fact p.Prime] {S T : Board} {y : ZMod p → ZMod p}

lemma bill_eval (p n : ℕ) (s : ℤ) (v : Point) :
    bill p n s v = 48*(centered p n v.2-s*centered p n v.1)^2+4 := by
  unfold bill intercept translate form centered
  push_cast
  ring

lemma both_bills (p n : ℕ) (S : Board) :
    (∑ v ∈ S, bill p n 1 v)+(∑ v ∈ S, bill p n (-1) v) =
    96*((∑ v ∈ S, (centered p n v.1)^2)+(∑ v ∈ S, (centered p n v.2)^2))+8*S.card := by
  have h : ∑ _v ∈ S, (8:ℝ) = 8*S.card := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [← h,← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro v _
  rw [bill_eval,bill_eval]
  push_cast
  ring

lemma line_moment (n : ℕ) (s : ℤ) (t : ZMod p) (cap : CapTwo T (form s))
    (res : ∀ v ∈ T, (form s v:ZMod p) = t) :
    (T.card:ℝ)^3 ≤ ∑ v ∈ T, bill p n s v := by
  have space : Spaced (T.image (form s)) (intercept p n s) := by
    apply line_space _ (a:=t)
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact res v hv
  have h := moment_two T (form s) space cap
  simp only [bill,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [h]

lemma graph_form (g : Graph S p y) {v : Point} (hv : v ∈ S) (s : ℤ) :
    (form s v:ZMod p) = diagonal y (s:ZMod p) (col p v) := by
  unfold form diagonal
  push_cast
  rw [← g.onGraph v hv]
  rfl

lemma site_estimate (g : Graph S p y) (n : ℕ) (s : ℤ) (cap : CapTwo S (form s))
    (i : ZMod p) : (load p S i)^3 ≤ costAt p n S s i := by
  apply line_moment n s (diagonal y s i) (cap.subset (filter_subset _ _))
  intro v hv
  obtain ⟨hs,e⟩ := mem_filter.mp hv
  rw [graph_form g hs,e]

lemma isolated_estimate (g : Graph S p y) (b : Four n S) (i : ZMod p) :
    4*(load p S i)^3-8*load p S i ≤ costAt p n S 1 i+costAt p n S (-1) i := by
  let T := fiber S (col p) i
  have sub : T ⊆ S := filter_subset _ _
  have hx : Spaced (T.image Prod.fst) (centered p n) := by
    apply axis_space _ (a:=i)
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hv).2
  have hy : Spaced (T.image Prod.snd) (centered p n) := by
    apply axis_space _ (a:=y i)
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    change row p v = y i
    rw [g.onGraph v (sub hv),(mem_filter.mp hv).2]
  have ax := moment_two T Prod.fst hx (b.column.subset sub)
  have ay := moment_two T Prod.snd hy (b.row.subset sub)
  unfold costAt load
  rw [both_bills]
  dsimp only [T] at ax ay
  linarith only [ax,ay]

lemma collapse {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (U : Finset α) (f : α → β) (g : β → γ) (t : γ) (w : α → ℝ) :
    (∑ i ∈ fiber (U.image f) g t, ∑ x ∈ fiber U f i, w x) =
      ∑ x ∈ fiber U (fun v => g (f v)) t, w x := by
  unfold fiber
  rw [sum_filter (s:=U) (fun v => g (f v) = t),
    ← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi : ∀ i ∈ U, f i ∈ U.image f)
      (fun x => if g (f x) = t then w x else 0),
    sum_filter (s:=U.image f)]
  refine sum_congr rfl ?_
  intro i hi
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

lemma group_estimate (g : Graph S p y) (n : ℕ) (s : ℤ) (cap : CapTwo S (form s)) :
    Projected (S.image (col p)) y s (load p S) (costAt p n S s) := by
  intro t
  let G := diagonal y (s:ZMod p)
  let U := fiber S (fun x => G (col p x)) t
  have res : ∀ v ∈ U, (form s v:ZMod p) = t := by
    intro v hv
    obtain ⟨hs,e⟩ := mem_filter.mp hv
    rw [graph_form g hs]
    exact e
  have mass : (∑ i ∈ fiber (S.image (col p)) G t, load p S i) = (U.card:ℝ) := by
    simpa [load,U] using collapse S (col p) G t (fun _ => 1)
  change (∑ i ∈ fiber (S.image (col p)) G t, load p S i)^3 ≤ _
  unfold costAt
  rw [mass,collapse]
  exact line_moment n s t (cap.subset (filter_subset _ _)) res

end ArcLift
