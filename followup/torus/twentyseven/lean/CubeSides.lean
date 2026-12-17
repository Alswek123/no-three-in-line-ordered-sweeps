import CubeFine

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

variable {m : ℕ} {c s δ : F}

theorem row_slope_size (h : Shape S 2) (e : δ ≠ 0) (c : F) :
    (cell S (c,δ)).card = 2 := by
  rcases tri δ with i|rfl|rfl
  · exact (e i).elim
  · exact h.pos _
  · exact h.neg _

theorem outer_size (h : Shape S 2) (e : δ ≠ 0) : (row S δ).card = 6 := by
  rw [← row_sum,fsum]
  simp only [row_slope_size h e]

theorem slant_eq (S : Board) (s c δ : F) :
    strip S (some s) (c,δ) = slant S (c-s*δ) s := on_line (by simp [z])
theorem deep_simple (h : Shape S 2) (e : δ ≠ 0) (c : F) : Simple S (c,δ) := by
  intro p hp q hq m
  by_contra! ne
  obtain ⟨d,hd⟩ := direction (high p) (high q)
  obtain ⟨pS,pa⟩ := in_box.mp hp
  have k : q ∈ deep S d p := by
    refine in_box.mpr ⟨in_box.mpr ⟨?_,m.symm⟩,hd.symm⟩
    rw [pa]
    exact hq
  have g := dbl (deep_here pS d) k ne
  have b := budget_cap h.cap pS d
  rw [pa] at b
  have v := strip_add S d (c,δ)
  rw [row_slope_size h e] at v
  cases d with
  | none =>
    change _ = (row S δ).card at v
    rw [outer_size h e] at v
    omega
  | some t =>
    rw [slant_eq,h.seven] at v
    omega

theorem outer_inj (h : Shape S 2) (e : δ ≠ 0) (s : F)
    (hp : p ∈ cell S (c,δ)) (hq : q ∈ cell S (c,δ)) (ne : p ≠ q) :
    z (some s) (mid p) ≠ z (some s) (mid q) := by
  intro k
  have l := (eq_mid (some s) ((in_box.mp hp).2.trans (in_box.mp hq).2.symm)).mpr k
  have k₁ : p ∈ site S (some s) (c,δ) (B (Z (some s) p)) := sure hp
  have k₂ : q ∈ site S (some s) (c,δ) (B (Z (some s) p)) := in_box.mpr ⟨hq,l.symm⟩
  have sp : Sparse S (some s) (c,δ) := sparse_of_size h.toLarge h.toLarge.max
    (by rw [slant_eq,h.seven];decide)
  obtain ⟨t,f⟩ := meet k₁ k₂ (fun e' => ne (deep_simple h e c _ hp _ hq e'))
  have b := match_stop h.cap k₁ k₂ ne f
  have g := away_two h.cap sp k₁ (dbl k₁ k₂ ne)
  have v := all_t S (some s) p
  rw [fsum,(in_box.mp hp).2] at v
  have i := strip_add S (some s) (c,δ)
  rw [row_slope_size h e,slant_eq,h.seven] at i
  have u₀ := g 0
  have u₁ := g 1
  have u₂ := g (-1)
  rcases tri t with rfl|rfl|rfl <;> omega

structure Side (S : Board) (δ : F) where
  x : F → F
  v : F → F
  nonzero : δ ≠ 0
  low : ∀ c p, p ∈ cell S (c,δ) → B p.2 = v c
  missing : ∀ c z, (∀ p ∈ cell S (c,δ), B p.1 ≠ z) → z = x c

theorem side_exists (h : Shape S 2) (e : δ ≠ 0) : Nonempty (Side S δ) := by
  have pairs (c : F) : ∃ p q, p ≠ q ∧ cell S (c,δ) = {p,q} :=
    card_eq_two.mp (row_slope_size h e c)
  choose p q ne eq using pairs
  have i (c : F) : p c ∈ cell S (c,δ) := by rw [eq];simp
  have j (c : F) : q c ∈ cell S (c,δ) := by rw [eq];simp
  have v (c : F) : B (p c).2 = B (q c).2 := by
    obtain ⟨d,hd⟩ := direction (mid (p c)) (mid (q c))
    cases d with
    | none => exact hd
    | some s => exact (outer_inj h e s (i c) (j c) (ne c) hd).elim
  have g (c : F) : B (p c).1 ≠ B (q c).1 := by
    simpa [z,mid] using outer_inj h e 0 (i c) (j c) (ne c)
  refine ⟨⟨fun c => -B (p c).1-B (q c).1,fun c => B (p c).2,e,?_,?_⟩⟩
  · intro c r hr
    rw [eq] at hr
    rcases mem_insert.mp hr with rfl|hr
    · rfl
    · rw [mem_singleton.mp hr];exact (v c).symm
  · intro c z' l
    linear_combination apart _ _ _ (g c) (l _ (i c)) (l _ (j c))

namespace Side
variable (L' : Side S δ)
theorem sum_ne (h : Shape S 2) : (∑ c, L'.v c) ≠ 0 := by
  intro z'
  let t := L'.v (-1)-L'.v 1
  have f (c : F) : L'.v c = t*c+L'.v 0 := by
    simpa only [z',neg_zero,zero_mul,zero_add,t] using interpolate L'.v c
  have g : row S δ ⊆ beam S none (0,δ) t (L'.v 0) := by
    intro p hp
    have v : base p = ((p.1:F),δ) := Prod.ext rfl (in_box.mp hp).2
    have e := L'.low (p.1:F) p (in_box.mpr ⟨(in_box.mp hp).1,v⟩)
    refine in_box.mpr ⟨hp,?_⟩
    change B p.2 - t*(p.1:F) = _
    rw [e,f]
    ring
  have sp : Sparse S none (0,δ) := by
    rintro ⟨x,y⟩ ey z'
    change y = δ at ey
    subst y
    exact (card_le_card (box_sub _ _ _)).trans_eq (row_slope_size h L'.nonzero x)
  have t' := (card_le_card g).trans (beam_four h.cap sp t (L'.v 0))
  rw [outer_size h L'.nonzero] at t'
  omega

theorem miss_at (h : Shape S 2) (A : Block S c 0) (g : PairAt A s t) :
    A.dblZ s + t*δ = B (R (c+s*δ) - R s*R δ) + L'.x (c+s*δ) - s*L'.v (c+s*δ) := by
  have k : A.dblZ s + t*δ - B (R (c+s*δ) - R s*R δ) + s*L'.v (c+s*δ) = L'.x (c+s*δ) := by
    apply L'.missing
    intro p hp f
    obtain ⟨pS,ep⟩ := in_box.mp hp
    have y : (p.2:F) = δ := congrArg Prod.snd ep
    have a := A.no_repeat h.cap g pS (by rw [ep];simp [z]) (by rw [y];exact L'.nonzero)
    apply a
    rw [low_coord _ _ _ _ ep,y,L'.low _ _ hp,f]
    ring
  linear_combination k

end Side

end Cube27
