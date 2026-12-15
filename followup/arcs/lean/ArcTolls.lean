import ArcSpacing

/-!
Exact small-block prices and numerical implications for the repeated-diagonal argument.
The input inequalities on counts are hypotheses. The geometric reduction to them
is explained in the accompanying note.
-/

namespace ArcLift.Repeated

def toll : ℕ → ℕ → ℕ → ℕ
  | 1,0,1 => 2
  | 1,0,2 | 2,0,1 => 4
  | 1,1,1 => 2
  | 1,2,1 => 3
  | 2,0,2 => 5
  | _,_,_ => 0

theorem short_axis (i j : ℕ) : toll i j 0 = 0 := by
  unfold toll
  split <;> simp_all

set_option maxHeartbeats 3000000 in
theorem axis :
    ∀ i j k u v w : Fin 3,
    i.val+u.val ≤ 2 → j.val+v.val ≤ 2 → k.val+w.val ≤ 2 →
    toll i j k + toll u v w ≤ 5 := by
  decide +kernel

def price (l t b c : ℕ) : Prop :=
    l ≤ 4 ∧ 4*l ≤ 10+t ∧
    ∀ m : Fin 3, l ≤ m.val+2 → (l = m.val+2 → b = 1 ∧ c = 1) →
        9*l ≤ 14+t+6*m.val

instance (l t b c : ℕ) : Decidable (price l t b c) := by
  unfold price
  infer_instance

/-- Values in matrix order a 0 b / 0 o 0 / c 0 d. -/
theorem even_block :
    ∀ a b c d o : Fin 2,
    a.val+d.val+o.val ≤ 2 → b.val+c.val+o.val ≤ 2 →
    price (a.val+b.val+c.val+d.val+o.val)
      (toll (a.val+b.val) o (c.val+d.val) + toll (a.val+c.val) o (b.val+d.val)) b c := by
  decide +kernel

/-- Values in matrix order 0 a 0 / b 0 c / 0 d 0. -/
theorem odd_block :
    ∀ a b c d : Fin 2,
    price (a.val+b.val+c.val+d.val)
      (toll a (b.val+c.val) d + toll b (a.val+d.val) c) 0 0 := by
  decide +kernel

theorem short_pair (l k : ℤ) (h : l+k ≤ 4) :
    5*(l-2)+5*(k-2) ≤ 0 := by omega

theorem long_pair (c d : ℤ) (h : c+d ≤ 2) :
    6*(c-1)+6*(d-1) ≤ 0 := by omega

theorem single (l c : ℤ) (h : l ≤ 4) (g : c ≤ 2) :
    5*(l-2) ≤ 10 ∧ 6*(c-1) ≤ 10 := by omega

/-- Combined consequence in the short-remainder range. -/
theorem small_two {p r N M t : ℕ} (tan : t+2*N ≤ 2*(p+2))
    (s : 9*M ≤ 20*N+10*r+10*t) : 9*M ≤ 10*(2*p+r)+40 := by omega

/-- From the saturation count on the two opposed diagonal families. -/
theorem middle_two {p r N M t F J : ℕ} (low : p ≤ 2*r)
    (tan : t+2*N ≤ 2*(p+2)) (large : 2*F+p ≤ 3*r+J)
    (s : 2*M+2*J ≤ 5*N+3*t+2*F) (simple : M ≤ 3*N+t) :
    15*M ≤ 17*(2*p+r)+80 := by omega

theorem upper_two {p r N M t : ℕ} (high : 2*p ≤ 3*r)
    (tan : t+2*N ≤ 2*(p+2)) (simple : M ≤ 3*N+t) (np : N ≤ p+2) :
    8*M ≤ 9*(2*p+r)+48 := by omega

end ArcLift.Repeated
