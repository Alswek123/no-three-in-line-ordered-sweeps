import Field

namespace Board

/-- Divided differences with a marked first vertex. The last argument
uses the four knots a, a, b, c. No differentiability assumption is needed. -/
structure DD where
  f : ℝ → ℝ
  g : ℝ → ℝ → ℝ
  h : ℝ → ℝ → ℝ → ℝ
  k : ℝ → ℝ → ℝ → ℝ
  gdiff : ∀ a b, (a-b)*g a b = f a - f b
  hdiff : ∀ a b c, (a-c)*h a b c = g a b - g b c
  hdiff' : ∀ a b c, (a-b)*h a b c = g a c - g b c
  kdiff : ∀ a b c, (a-c)*k a b c = h a a b - h a b c
  kdiff' : ∀ a b c, (a-b)*k a b c = h a a c - h a b c

variable (r : Root) (F : DD)

def price (j : Nat) (x : ℝ) : ℝ :=
  match j with
  | 1 => F.f x
  | 2 => F.g x x
  | 3 => F.h x x x
  | _ => 0

def read (u : Term) := ev r u.wt * price F u.tag (ev r u.knot)
def value (b : Bag) := (b.map (read r F)).sum
def represents (b : Bag) (x : ℝ) : Prop := clean b = true → value r F b = x

theorem leaf_rep (j : Nat) (z w : Z) :
    represents r F (leaf j z w) (ev r w * price F j (ev r z)) := by
  intro _
  simp [value,leaf,read]

theorem bad_rep (z w : Z) (s : ℝ) : represents r F (leaf 0 z w) s := by
  simp [represents,clean,leaf]

theorem append_rep {a b : Bag} {x y : ℝ}
    (ha : represents r F a x) (hb : represents r F b y) :
    represents r F (a ++ b) (x+y) := by
  intro hc
  have h : clean a = true ∧ clean b = true := by simpa [clean] using hc
  rw [← ha h.1, ← hb h.2]
  simp [value]

theorem split_rep (w a b : Z) (body : Z → Bag) (x y z : ℝ)
    (h : (ev r a - ev r b) * x = y-z)
    (spec : ∀ u, represents r F (body u) (ev r u * y + ev r u.neg * z)) :
    represents r F (split w (a.sub b) body) (ev r w * x) := by
  unfold split
  dsimp only
  split_ifs with hm
  · intro hc
    rw [spec _ hc,ev_neg]
    have hp := congrArg (ev r) hm
    rw [ev_mul,ev_sub] at hp
    rw [← hp,mul_assoc,h]
    ring
  · exact bad_rep r F _ _ _

theorem two_rep (w a b : Z) :
    represents r F (two w a b) (ev r w * F.g (ev r a) (ev r b)) := by
  unfold two
  split_ifs with h
  · subst b
    exact leaf_rep r F 2 a w
  · apply split_rep r F _ _ _ _ _ _ _ (F.gdiff _ _)
    intro u
    exact append_rep r F (leaf_rep r F 1 a u) (leaf_rep r F 1 b u.neg)

theorem three_rep (w a b c : Z) :
    represents r F (three w a b c) (ev r w * F.h (ev r a) (ev r b) (ev r c)) := by
  unfold three
  split_ifs with hc hb
  · subst c; subst b
    exact leaf_rep r F 3 a w
  · apply split_rep r F _ _ _ _ _ _ _ (F.hdiff' _ _ _)
    exact fun u => append_rep r F (two_rep r F u a c) (two_rep r F u.neg b c)
  · apply split_rep r F _ _ _ _ _ _ _ (F.hdiff _ _ _)
    exact fun u => append_rep r F (two_rep r F u a b) (two_rep r F u.neg b c)

theorem four_rep (w a b c : Z) :
    represents r F (four w a b c) (ev r w * F.k (ev r a) (ev r b) (ev r c)) := by
  unfold four
  split_ifs
  · exact bad_rep r F _ _ _
  · apply split_rep r F _ _ _ _ _ _ _ (F.kdiff' _ _ _)
    exact fun u => append_rep r F (three_rep r F u a a c) (three_rep r F u.neg a b c)
  · apply split_rep r F _ _ _ _ _ _ _ (F.kdiff _ _ _)
    exact fun u => append_rep r F (three_rep r F u a a b) (three_rep r F u.neg a b c)

end Board
