import CubeOne

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x t k : F}

variable {m : ℕ} {c s δ : F}

structure Foot (S : Board) (e : F) where
  p : Pt
  mem : p ∈ cell S (e,-1)
abbrev Bottom (S : Board) := ∀ e, Foot S e
theorem getFoot (h : Shape S 3) (e : F) : Nonempty (Foot S e) := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (cell S (e,-1)).card by rw [h.neg];decide)
  exact ⟨⟨p,hp⟩⟩

namespace Foot
variable {e : F} (O : Foot S e)
theorem here : O.p ∈ S := (in_box.mp O.mem).1
theorem pos : base O.p = (e,-1) := (in_box.mp O.mem).2
theorem y : (O.p.2:F) = -1 := congrArg Prod.snd O.pos
def fx : F := B O.p.1
def fy : F := B O.p.2
def oz (s : F) := B (Z (some s) O.p)
theorem low (s : F) : O.oz s = B (R e+R s) + O.fx - s*O.fy := by
  rw [oz,low_coord _ _ _ _ O.pos]
  simp [fx,fy]
theorem yD : (O.p.2:D) = -1 + E O.fy := by rw [e_split,O.y,i_neg,i1,fy]
end Foot

section
variable (A : Block S c 0) (G : Block S (c+s) 1) (O : Foot S (c-s))

theorem tilt_g : z (some s) (c+s,1) = z (some s) (c,0) := by simp [z]
theorem tilt_e : z (some s) (c-s,-1) = z (some s) (c,0) := by simp [z]
theorem theta_a (h : Cap 27 27 S) : PairAt A s (G.dblZ s-A.dblZ s+G.a) := by
  obtain ⟨t,k⟩ := A.pair_at s
  have g := A.miss h k G tilt_g (by decide)
  have v : G.dblZ s-A.dblZ s+G.a = t := by
    rw [sub_zero,mul_one] at g
    linear_combination -g
  rwa [v]
theorem theta_b (h : Cap 27 27 S) : PairAt G s (G.dblZ s-A.dblZ s-A.a) := by
  obtain ⟨t,k⟩ := G.pair_at s
  have g := G.miss h k A tilt_g.symm (by decide)
  have v : G.dblZ s-A.dblZ s-A.a = t := by
    simp only [zero_sub,mul_neg,mul_one] at g
    linear_combination g
  rwa [v]

theorem forbid_five (h : Shape S 3) : A.dblZ s + G.dblZ s + O.oz s ≠ 0 := by
  intro e
  let t := G.dblZ s-A.dblZ s
  let W' := away S (some s) (A.p (A.plus s)) t
  have add {p : Pt} (pS : p ∈ S) (hz : z (some s) (base p) = z (some s) (c,0))
      (ne : (p.2:F) ≠ 0) (f : B (Z (some s) p) = A.dblZ s + t*(p.2:F)) : p ∈ W' := by
    refine in_box.mpr ⟨in_rest.mpr ⟨pS,?_,?_⟩,?_⟩
    · rw [A.base_p];exact hz
    · rw [A.base_p];exact ne_of_apply_ne Prod.snd ne
    · rw [T,T,A.base_p,A.plus_z,f]
      simp only [u,base]
      ring
  have gp : G.p (G.plus s) ∈ W' := add (G.inS _) (by rw [G.base_p];exact tilt_g)
    (by rw [G.lowY];decide) (by rw [G.plus_z,G.lowY];unfold t;ring)
  have gm : G.p (G.minus s) ∈ W' := add (G.inS _) (by rw [G.base_p];exact tilt_g)
    (by rw [G.lowY];decide) (by rw [G.minus_z,G.lowY];unfold t;ring)
  have op : O.p ∈ W' := add O.here (by rw [O.pos];exact tilt_e) (by rw [O.y];decide) (by
    rw [O.y]
    change O.oz s = _
    unfold t
    linear_combination (norm := fring) e)
  have no (y : F) : G.p y ≠ O.p := by
    apply ne_of_apply_ne (fun p : Pt => (p.2:F))
    rw [G.lowY,O.y]
    exact neg_ne
  have g := triple gp gm op (G.both s) (no _) (no _)
  have l : W'.card ≤ 2 := away_two h.cap (h.noThree c s) (A.plus_site s) (A.doubled s) t
  omega

theorem low_rule (h : Shape S 3) :
    A.a = G.a ∧ A.dblZ s + G.dblZ s + O.oz s = A.a := by
  have i := A.no_repeat h.cap (theta_a A G h.cap) O.here (by rw [O.pos];exact tilt_e)
    (by rw [O.y];decide)
  have j := G.no_repeat h.cap (theta_b A G h.cap) O.here
    (by rw [O.pos];exact tilt_e.trans tilt_g.symm)
    (by rw [O.y];decide)
  rw [O.y] at i j
  have k := forbid_five A G O h
  let l := A.dblZ s+G.dblZ s+O.oz s
  have u : l ≠ -G.a := by
    intro e
    apply i
    change O.oz s = _
    unfold l at e
    linear_combination (norm := fring) e
  have v : l ≠ -A.a := by
    intro e
    apply j
    change O.oz s = _
    unfold l at e
    linear_combination (norm := fring) e
  have rule : ∀ a b : F, a ≠ 0 → b ≠ 0 → a ≠ -b → a=b := by decide
  have e := rule _ _ k A.nz v
  exact ⟨e.symm.trans (rule _ _ k G.nz u),e⟩
end

abbrev Top (S : Board) := RowData S 0
abbrev Next (S : Board) := RowData S 1

structure PairRows (S : Board) where
  shape : Shape S 3
  A : Top S
  G : Next S
  O : Bottom S
  normA : ∀ c, (A c).a = 1
  normG : ∀ c, (G c).a = 1

theorem two_rows (h : Shape S 3) : ∃ S', Nonempty (PairRows S') := by
  let A : Top S := fun c => Classical.choice (block_exists h h.zero c)
  let G : Next S := fun c => Classical.choice (block_exists h (δ:=1) h.pos c)
  let O : Bottom S := fun c => Classical.choice (getFoot h c)
  have equal (c d : F) : (A c).a = (G d).a := by
    have e := (low_rule (A c) (G (c+(d-c))) (O (c-(d-c))) h).1
    exact e.trans (congrArg (fun z => (G z).a) (show c+(d-c) = d by ring))
  have a (c : F) := (equal c 0).trans (equal 0 0).symm
  have b (d : F) := (equal 0 d).symm
  rcases tri (A 0).a with i|i|i
  · exact ((A 0).nz i).elim
  · exact ⟨S,⟨⟨h,A,G,O,fun c => (a c).trans i,fun d => (b d).trans i⟩⟩⟩
  · have rev {δ : F} (B' : RowData S δ) (n : ∀ c, (B' c).a = (A 0).a)
        (c : F) : ∃ q : Block (S.image flipX) c δ, q.a = 1 := by
      obtain ⟨d,rfl⟩ : ∃ d, c = -d := ⟨-c,by simp⟩
      exact ⟨(B' d).flip,by simp [Block.flip,n d,i]⟩
    choose A' a' using rev A a
    choose G' b' using rev G b
    exact ⟨_,⟨⟨h.flip,A',G',fun e => Classical.choice (getFoot h.flip e),a',b'⟩⟩⟩

end Cube27
