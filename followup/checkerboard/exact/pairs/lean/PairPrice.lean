import PairSites

/-! Each retained endpoint has a dual variable. Substituting those variables
in the real equations matches the affine enclosures used by the finite test. -/
namespace PairTest
noncomputable section

def readAt {n : ℕ} (i : ℕ) : Price n := if h : i < n then LinearMap.proj ⟨i,h⟩ else 0
theorem readData {n : ℕ} {cs : List Int} (hc : cs.length = n) (i : ℕ) :
    readAt i (dataVec n cs) = (valueAt cs i:ℝ) := by
  unfold readAt
  split
  · rfl
  · rename_i h
    have hl : cs.length ≤ i := by omega
    simp [valueAt,List.getD_eq_getElem?_getD,List.getElem?_eq_none hl]

def Move.cost (e : Shape) (m : Move) : ℝ :=
  match m.rate with
  | .step => 1/(m.dst.val e-m.src.val e)
  | .one => 1
  | .vertical => -(cornerX e / cornerY e)
  | .third => -(1/3)
  | .diff => -(cornerX e / -e.c)
  | .sum => -(cornerX e / (cornerX e + cornerY e))

def keyPrice (g : Grid) (n : ℕ) (k : Key) : Price n := readAt (g.keys.idxOf k)
def movePrice (g : Grid) (e : Shape) (n : ℕ) (m : Move) : Price n :=
  m.cost e • (keyPrice g n ⟨m.ch,m.src⟩ - keyPrice g n ⟨m.ch,m.dst⟩)
def prices (g : Grid) (e : Shape) (n : ℕ) : List Move → Price n
  | [] => 0
  | m::ms => movePrice g e n m + prices g e n ms

variable {s : Band} {e : Shape} {z : ℝ} {g : Grid}

theorem models {ms : List Move} (n : ℕ)
    (h : ∀ m ∈ ms, Holds z (m.gain s) (m.cost e)) :
    Models z (ms.map (Move.arm g s)) (prices g e n ms) := by
  intro cs hc
  induction ms with
  | nil => simpa [prices,form] using holds_zero z
  | cons m ms ih =>
    have a := h m (by simp)
    have b := ih (fun x k => h x (List.mem_cons_of_mem _ k))
    let u := g.keys.idxOf ⟨m.ch,m.src⟩
    let v := g.keys.idxOf ⟨m.ch,m.dst⟩
    have c := a.times (valueAt cs u - valueAt cs v)
    simp only [Int.cast_sub] at c
    simp only [prices,movePrice,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      keyPrice,smul_eq_mul,readData hc,List.map_cons,form,Move.arm]
    rw [mul_comm (Move.cost e m)]
    exact c.plus b

theorem step_holds (k : Encloses s e z) {m : Move} (h : m.regular s = true)
    (r : m.rate = .step) :
    Holds z (m.gain s) (m.cost e) ∧ m.dst.val e - m.src.val e ≠ 0 := by
  have ha := k.affine (m.dst.sub m.src)
  rw [aval_sub] at ha
  have hb : 0 < low ((m.dst.sub m.src).atBox (ends s)) := of_decide_eq_true h
  simp only [Move.gain,Move.cost,r]
  exact ⟨(holds_one z).ratio ha k.unit hb,ha.ne k.unit hb⟩

theorem target_holds (k : Encloses s e z) (h : Regular g s) :
    ∀ m ∈ g.goal, Holds z (m.gain s) (m.cost e) := by
  intro m hm
  have th : Holds z (box (3*H)) 3 := by norm_num [Holds,box,center,H,P]
  have ht := ((holds_one z).ratio th k.unit (by decide)).neg
  by_cases hg : g.patch = true
  · obtain ⟨y,u,v,_⟩ := h.patch hg
    have h₁ := (k.cx.ratio k.cy k.unit y).neg
    have h₂ := (k.cx.ratio k.c.neg k.unit u).neg
    have h₃ := (k.cx.ratio (k.cx.plus k.cy) k.unit v).neg
    simp only [Grid.goal,hg,if_true,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact holds_one z | exact ht | exact h₁ | exact h₂ | exact h₃
  · unfold Grid.goal at hm
    dsimp only at hm
    rw [if_neg hg] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> exact holds_one z

theorem each_step {x : Edge} {m : Move} (h : m ∈ x.moves) : m.rate = .step := by
  simp only [Edge.moves,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem edge_holds (k : Encloses s e z) (h : Regular g s) {x : Edge} (hx : x ∈ g.edges) :
    ∀ m ∈ x.moves, Holds z (m.gain s) (m.cost e) :=
  fun _ hm => (step_holds k (h.normal _ hx _ hm) (each_step hm)).1

theorem normal (k : Encloses s e z) (h : Regular g s) {x : Edge} (hx : x ∈ g.edges)
    {m : Move} (hm : m ∈ x.moves) : m.dst.val e - m.src.val e ≠ 0 :=
  (step_holds k (h.normal _ hx _ hm) (each_step hm)).2

end
end PairTest
