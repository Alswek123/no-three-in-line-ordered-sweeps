import CubeBudget

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

structure Large (S : Board) : Prop where
  cap : Cap 27 27 S
  big : 21 ≤ S.card

def Sparse (S : Board) (d : J) (a : V) : Prop :=
  ∀ b, z d b = z d a → ∀ x, (site S d b x).card ≤ 2
def Simple (S : Board) (a : V) : Prop :=
  ∀ p ∈ cell S a, ∀ q ∈ cell S a, mid p = mid q → p = q

theorem Simple.one (s : Simple S a) (hp : p ∈ cell S a) :
    (subcell S p).card ≤ 1 := by
  unfold subcell
  rw [(in_box.mp hp).2]
  exact box_inj s _

theorem site_eq (hp : p ∈ site S d a x) : cluster S d p = site S d a x := by
  obtain ⟨ha,hx⟩ := in_box.mp hp
  unfold cluster
  rw [(in_box.mp ha).2,hx]
theorem site_here (hp : p ∈ site S d a x) : p ∈ S ∧ base p = a ∧ B (Z d p) = x :=
  ⟨(in_box.mp (in_box.mp hp).1).1,(in_box.mp (in_box.mp hp).1).2,(in_box.mp hp).2⟩

theorem large_site (h : Large S) (e : 3 ≤ (site S d a x).card) :
    (rest S d a).card ≤ 3 := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (site S d a x).card by omega)
  obtain ⟨pS,pa,_⟩ := site_here hp
  have lim := sub_two h.cap h.big pS
  obtain ⟨q,hq,ne⟩ := exists_mem_not_mem_of_card_lt_card
    (show (subcell S p).card < (site S d a x).card by omega)
  obtain ⟨qS,qa,_⟩ := site_here hq
  have dm : mid q ≠ mid p := by
    intro eq
    apply ne
    exact in_box.mpr ⟨in_box.mpr ⟨qS,qa.trans pa.symm⟩,eq⟩
  have du : Disjoint (subcell S p) (subcell S q) :=
    disjoint_left.mpr (fun _ g k => dm ((in_box.mp k).2.symm.trans (in_box.mp g).2))
  have sp := sub_cl S p d
  have sq := sub_cl S q d
  rw [site_eq hp] at sp
  rw [site_eq hq] at sq
  have l := card_le_card (union_subset sp sq)
  rw [card_union_of_disjoint du] at l
  have i := budget_out h.cap pS d
  have j := budget_out h.cap qS d
  rw [site_eq hp,pa] at i
  rw [site_eq hq,qa] at j
  omega

theorem sparse_of_size (h : Large S) {m : ℕ} (bound : ∀ b, (cell S b).card ≤ m)
    (size : m+3 < (strip S d a).card) : Sparse S d a := by
  intro b e x
  by_contra! hx
  have k := large_site h hx
  have t := strip_add S d b
  rw [on_line e] at t
  have g := bound b
  omega

theorem beam_cut (S : Board) (d : J) (a b : V) (t y : F) (e : z d b = z d a) :
    box (beam S d a t y) (fun p => u d (base p)) (u d b) =
      site S d b (y+t*u d b) := by
  ext p
  simp only [beam,site,strip,cell,in_box,T]
  constructor
  · rintro ⟨⟨⟨hp,pz⟩,py⟩,pu⟩
    rw [pu] at py
    exact ⟨⟨hp,zu (pz.trans e.symm) pu⟩,sub_eq_iff_eq_add.mp py⟩
  · rintro ⟨⟨hp,pb⟩,hy⟩
    rw [pb,hy,add_sub_cancel_right]
    exact ⟨⟨⟨hp,e⟩,rfl⟩,rfl⟩

theorem beam_four (h : Cap 27 27 S) (sp : Sparse S d a) (t y : F) :
    (beam S d a t y).card ≤ 4 := by
  apply planar (X:=fun p => u d (base p)) (Y:=W d t)
  · exact thin h d a t y
  intro x
  by_cases he : (box (beam S d a t y) (fun p => u d (base p)) x).Nonempty
  · obtain ⟨p,hp⟩ := he
    obtain ⟨h₁,rfl⟩ := in_box.mp hp
    have e := (in_box.mp (in_box.mp h₁).1).2
    rw [beam_cut S _ _ _ _ _ e]
    exact sp _ e _
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    decide

theorem away_two (h : Cap 27 27 S) (sp : Sparse S d a) (hp : p ∈ site S d a x)
    (e : 2 ≤ (site S d a x).card) (t : F) : (away S d p t).card ≤ 2 := by
  have g := parts S d p t
  rw [site_eq hp,(site_here hp).2.1] at g
  have l := beam_four h sp t (T d t p)
  omega

theorem site_six (h : Large S) (ha : Peak S a) (e : 2 ≤ (site S d a x).card) :
    (rest S d a).card ≤ 6 := by
  by_contra! hn
  have g := strip_add S d a
  have sp := sparse_of_size (d:=d) (a:=a) h ha (by omega)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (site S d a x).card by omega)
  have l := sum_le_sum (s:=univ) (fun t _ => away_two h.cap sp hp e t)
  rw [all_t,(site_here hp).2.1,sum_const,card_univ,fCard,smul_eq_mul] at l
  omega

theorem match_stop (h : Cap 27 27 S) (hp : p ∈ site S d a x) (hq : q ∈ site S d a x)
    (ne : p ≠ q) (f : W d t p = W d t q) : (away S d p t).card = 0 := by
  have i : p ∈ matchW S d p t := in_box.mpr ⟨cl_here (site_here hp).1 _,rfl⟩
  have j : q ∈ matchW S d p t := in_box.mpr ⟨by rw [site_eq hp];exact hq,f.symm⟩
  have l := dbl i j ne
  have g := one_t h d p t
  omega

theorem meet (hp : p ∈ site S d a x) (hq : q ∈ site S d a x)
    (m : mid p ≠ mid q) : ∃ t, W d t p = W d t q := by
  have e := (site_here hp).2.1.trans (site_here hq).2.1.symm
  have g := (in_box.mp hp).2.trans (in_box.mp hq).2.symm
  have f := (eq_mid d e).mp g
  have l : u d (mid p) ≠ u d (mid q) := fun u' => m (zu f u')
  refine ⟨(B (tail (Z d p))-B (tail (Z d q))) / (u d (mid p)-u d (mid q)),?_⟩
  rw [← sub_eq_zero,diff_w d _ e g,div_mul_cancel₀ _ (sub_ne_zero.mpr l),sub_self]

theorem site_four (h : Large S) (ha : Peak S a)
    (hp : p ∈ site S d a x) (hq : q ∈ site S d a x) (m : mid p ≠ mid q) :
    (rest S d a).card ≤ 4 := by
  by_contra! hn
  have g := strip_add S d a
  have sp := sparse_of_size (d:=d) (a:=a) h ha (by omega)
  have ne := ne_of_apply_ne mid m
  have e := dbl hp hq ne
  obtain ⟨t,f⟩ := meet hp hq m
  have l := match_stop h.cap hp hq ne f
  have i := all_t S d p
  rw [fsum,(site_here hp).2.1] at i
  have c := away_two h.cap sp hp e 0
  have b := away_two h.cap sp hp e 1
  have w := away_two h.cap sp hp e (-1)
  rcases tri t with rfl|rfl|rfl <;> omega

end Cube27
