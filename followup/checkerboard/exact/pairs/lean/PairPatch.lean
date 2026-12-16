import PairSticks

/-! Corner links for the short first interval. The two parallel links have
mass t each. The link from the origin has mass u, possibly zero. -/
namespace PairTest
noncomputable section

def corner (t u v : ℝ) : List Stick :=
  [⟨u,1-2*t,u+t,1,false,true,t,1,1/2,1/3,-1⟩,
   ⟨u+t,1-2*t,u+2*t,1,false,true,t,1,1/2,1/3,-1⟩,
   ⟨0,0,u,v,false,false,u,1,u/v,u/(u+v),u/(u-v)⟩]

theorem corner_sound {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : v ≠ 0)
    (hs : u+v ≠ 0) (hd : u-v ≠ 0) : sound (corner t u v) := by
  intro x hx
  simp only [corner,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · constructor
    · exact ht
    all_goals dsimp only; ring
  · constructor
    · exact ht
    all_goals dsimp only; ring
  · constructor
    · exact hu
    all_goals simp only [sub_zero,add_zero,mul_one,mul_div_cancel₀ _ hv,
                         mul_div_cancel₀ _ hs,mul_div_cancel₀ _ hd]

variable {g : Grid} {e : Shape} {n : ℕ}

def extra (g : Grid) (e : Shape) :=
  if g.patch then corner (len e) (cornerX e) (cornerY e) else []
def full (s : Scheme g e n) := core s ++ extra g e

theorem full_count (s : Scheme g e n) : (full s).length ≤ 30 := by
  have h := s.count
  cases k : g.patch <;> simpa [full,core,extra,corner,k] using h

def ShortOK (e : Shape) : Prop := 0 < len e ∧ (len e ≤ 12/100 → 0 ≤ cornerX e)

theorem full_sound (s : Scheme g e n) (h : ShortOK e) : sound (full s) := by
  intro x hx
  rcases List.mem_append.mp hx with y|y
  · exact core_sound s x y
  unfold extra at y
  split at y
  · rename_i k
    obtain ⟨hh,a,b,c⟩ := s.extra k
    have d : cornerX e - cornerY e ≠ 0 := by
      unfold cornerY
      rw [sub_sub_cancel]
      exact neg_ne_zero.mp b
    exact corner_sound h.1.le (h.2 hh) a c d x y
  · simp at y

theorem patch_bill (F : Values) (h : FrameOK g) :
    tally g e F g.goal + collect (extra g e) F = quota e F := by
  have f := sites e h
  by_cases k : g.patch = true
  · have he₁ : cornerX e - (1-2*len e) = e.a + len e := by unfold cornerX; ring
    have he₂ : cornerX e + len e - 1 = e.a := by unfold cornerX; ring
    have he₃ : cornerX e + len e - (1-2*len e) = e.b := by unfold cornerX len; ring
    have he₄ : cornerX e + 2*len e - 1 = e.a + len e := by unfold cornerX; ring
    have ha : cornerX e + (1-2*len e) = 1+cornerX e-2*len e := by ring
    have hb : cornerX e + len e + 1 = 1+cornerX e+len e := by ring
    have hc : cornerX e + len e + (1-2*len e) = 1+cornerX e-len e := by ring
    have hd : cornerX e + 2*len e + 1 = 1+cornerX e+2*len e := by ring
    have hv : cornerX e - cornerY e = e.c := by unfold cornerY; ring
    simp only [Grid.goal,extra,k,if_true,tally,Move.cost,site_add,site_sub,
      f.x,f.y,f.z,f.o,f.t,f.u,f.v,f.two,f.c,f.d,startX,endY,quota,collect,corner,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,bill,side,Bool.false_eq_true,if_false,
      he₁,he₂,he₃,he₄,ha,hb,hc,hd,hv,add_zero,sub_zero]
    ring
  · simp only [Grid.goal,extra,k,Bool.false_eq_true,if_false,tally,Move.cost,f.x,f.y,f.o,f.z,
      f.a,f.b,f.c,f.d,startX,endY,quota,collect,List.map_nil,List.sum_nil]
    ring

theorem full_reduced (s : Scheme g e n) (F : Values) (hf : Drops g e F) :
    Meets (full s) e F := by
  unfold Meets full collect
  rw [List.map_append,List.sum_append]
  exact (congrArg (· + collect (extra g e) F) (core_eq s F hf)).trans (patch_bill F s.ok)

end
end PairTest
