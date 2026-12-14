import Reduction
namespace Board

variable (r : Root) (F : DD)

@[simp] theorem value_nil : value r F [] = 0 := rfl
@[simp] theorem value_cons (a : Term) (xs : Bag) :
    value r F (a :: xs) = read r F a + value r F xs := by simp [value]

theorem put_value (a : Term) (xs : Bag) :
    value r F (put a xs) = read r F a + value r F xs := by
  induction xs with
  | nil => simp [put]
  | cons b bs ih =>
    rw [put]
    split_ifs with h
    · simp only [value_cons,read,ev_plus,h.1,h.2]
      ring
    · simp only [value_cons,ih]
      ring

theorem clean_cons (a : Term) (xs : Bag) :
    clean (a::xs) = true ↔ a.tag ≠ 0 ∧ clean xs = true := by simp [clean]

theorem put_clean (a : Term) (xs : Bag) :
    clean (put a xs) = true ↔ a.tag ≠ 0 ∧ clean xs = true := by
  induction xs with
  | nil => simp [put,clean]
  | cons b bs ih =>
    rw [put]
    split_ifs with h
    · simp [clean_cons,h.1]
    · simp only [clean_cons,ih]
      tauto

theorem merge_rep {a b : Bag} {x y : ℝ}
    (ha : represents r F a x) (hb : represents r F b y) :
    represents r F (merge a b) (x+y) := by
  have both : ∀ xs : Bag, clean (merge xs b) = true →
      clean xs = true ∧ clean b = true ∧ value r F (merge xs b) = value r F xs + value r F b := by
    intro xs
    induction xs with
    | nil => intro hc; exact ⟨rfl,hc,by simp [merge]⟩
    | cons u us ih =>
      change clean (put u (merge us b)) = true → _
      intro hc
      obtain ⟨hu,hs⟩ := (put_clean _ _).mp hc
      obtain ⟨hu',hb',hv⟩ := ih hs
      refine ⟨(clean_cons _ _).mpr ⟨hu,hu'⟩,hb',?_⟩
      change value r F (put u (merge us b)) = _
      rw [put_value,hv,value_cons,add_assoc]
  intro hc
  obtain ⟨ca,cb,h⟩ := both a hc
  rw [h,ha ca,hb cb]

theorem zero_value {b : Bag} (h : empty b = true) :
    clean b = true ∧ value r F b = 0 := by
  induction b with
  | nil => exact ⟨rfl,rfl⟩
  | cons u us ih =>
    have hh : (u.tag ≠ 0 ∧ u.wt = Z.of 0) ∧ empty us = true := by simpa [empty] using h
    obtain ⟨hc,hv⟩ := ih hh.2
    exact ⟨(clean_cons _ _).mpr ⟨hh.1.1,hc⟩,by simp [read,hh.1.2,hv]⟩

theorem sum_eq {xs : List Atom} {f : Atom → Bag} {p : Atom → ℝ}
    {b : Bag} {v : ℝ} (h : ∀ u, represents r F (f u) (p u))
    (targetRep : represents r F b v)
    (checked : empty (accumulate f xs b) = true) :
    (xs.map p).sum = -v := by
  have hh : represents r F (accumulate f xs b) ((xs.map p).sum + v) := by
    clear checked
    induction xs with
    | nil => simpa [accumulate] using targetRep
    | cons u us ih =>
      simpa only [accumulate,List.map_cons,List.sum_cons,add_assoc] using merge_rep r F (h u) ih
  obtain ⟨hc,hv⟩ := zero_value r F checked
  exact eq_neg_of_add_eq_zero_left ((hh hc).symm.trans hv)

def test (f : Vertex → Z) (s : Atom) :=
  ev r s.mass * F.k (ev r (f s.a)) (ev r (f s.b)) (ev r (f s.c))

def posDiag (p : Vertex) := p.u.plus p.v
def negDiag (p : Vertex) := p.u.sub p.v

def jump (l u : ℝ) := F.h u u u - F.h l l l

theorem target_rep (d : Int) (l u : Z) :
    represents r F (target d l u) (-((d:ℝ) * jump F (ev r l) (ev r u))) := by
  have h := append_rep r F (leaf_rep r F 3 l (.of d)) (leaf_rep r F 3 u (.of (-d)))
  unfold target
  intro hc
  rw [h hc]
  simp only [ev_of,price,jump,Int.cast_neg]
  ring

end Board
