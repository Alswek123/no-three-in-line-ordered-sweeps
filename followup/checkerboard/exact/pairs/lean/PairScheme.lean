import PairPrice

namespace PairTest
noncomputable section

abbrev Values := Channel → ℝ → ℝ
def readKey (g : Grid) (e : Shape) (F : Values) (k : Key) : ℝ :=
  F k.ch (atSite g e k.loc)
def Drops (g : Grid) (e : Shape) (F : Values) : Prop :=
  ∀ k ∈ g.omitted, readKey g e F k = 0

def tally (g : Grid) (e : Shape) (F : Values) : List Move → ℝ
  | [] => 0
  | m::ms => m.cost e * (F m.ch (atSite g e m.src) - F m.ch (atSite g e m.dst))
             + tally g e F ms

variable {s : Band} {e : Shape} {z : ℝ} {g : Grid} {n : ℕ} {F : Values}
def vector (hn : g.keys.length = n) (e : Shape) (F : Values) : Vec n :=
  fun i => readKey g e F (g.keys[i.val]'(by rw [hn]; exact i.isLt))

theorem read_key (hn : g.keys.length = n) (hf : Drops g e F)
    {k : Key} (h : k ∈ g.keys ∨ k ∈ g.omitted) :
    keyPrice g n k (vector hn e F) = readKey g e F k := by
  unfold keyPrice readAt
  split
  · rename_i hi
    change readKey g e F (g.keys[g.keys.idxOf k]'(by omega)) = _
    rw [List.getElem_idxOf]
  · rename_i hi
    have hd : k ∉ g.keys := by
      intro hh
      exact hi (by rw [← hn]; exact List.idxOf_lt_length_iff.mpr hh)
    exact (hf k (h.resolve_left hd)).symm

theorem read_prices (hn : g.keys.length = n) (hf : Drops g e F)
    {ms : List Move} (hs : ∀ m ∈ ms, g.covers m) :
    prices g e n ms (vector hn e F) = tally g e F ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨ha,hb⟩ := hs m (by simp)
    rw [prices,LinearMap.add_apply,movePrice,LinearMap.smul_apply,LinearMap.sub_apply,
      read_key hn hf ha,read_key hn hf hb,ih (fun _ h => hs _ (List.mem_cons_of_mem _ h))]
    rfl

structure Scheme (g : Grid) (e : Shape) (n : ℕ) where
  ok : FrameOK g
  count : n + (if g.patch then 3 else 0) ≤ 30
  order : e.c < auxA g e ∧ auxA g e < auxB g e ∧ auxB g e < e.d ∧ 0 < endY g e
  extra : g.patch = true → len e ≤ 12/100 ∧ cornerY e ≠ 0 ∧ -e.c ≠ 0 ∧ cornerX e+cornerY e ≠ 0
  edge : Fin n → Edge
  w : Vec n
  pos : ∀ i, 0 < w i
  live : ∀ i, ∀ m ∈ (edge i).moves, m.dst.val e - m.src.val e ≠ 0
  eqn : ∀ F, Drops g e F →
    (∑ i, tally g e F (edge i).moves * w i) = tally g e F g.goal

theorem make_scheme {p : Panel} (ok : g.ok = true) (hp : g.test p = true)
    (h : Encloses p.band e z) : ∃ n, Nonempty (Scheme g e n) := by
  have hf := frame_ok ok
  simp only [Grid.test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hs,hreg⟩,hlen⟩,hv⟩ := hp
  have hreg := regular_ok hreg
  let xs := g.items p
  have hx : xs.length = g.edges.length := by simp [xs,Grid.items,hlen]
  let f := fun i : Fin xs.length => g.edges[i.val]'(hx ▸ i.isLt)
  have hm (i : Fin xs.length) : f i ∈ g.edges := List.getElem_mem _
  have he (i : Fin xs.length) : (xs.get i).col = (f i).moves.map (Move.arm g p.band) := by
    unfold xs Grid.items
    rw [List.get_eq_getElem,List.getElem_zipWith]
    rfl
  let v := fun i => prices g e xs.length (f i).moves
  let b := prices g e xs.length g.goal
  have hf' (i : Fin xs.length) : Models z (xs.get i).col (v i) := by
    rw [he]
    exact models _ (edge_holds h hreg (hm i))
  obtain ⟨q,hq,eq⟩ := solve hv h.unit v b hf' (models _ (target_holds h hreg))
  refine ⟨xs.length,⟨⟨hf,by rw [hx]; exact hf.bound,hreg.order hf h,?_,f,q,hq,?_,?_⟩⟩⟩
  · intro k
    have a := hreg.patch k
    exact ⟨hreg.short hs h k,h.cy.ne h.unit a.1,h.c.neg.ne h.unit a.2.1,
      (h.cx.plus h.cy).ne h.unit a.2.2.1⟩
  · intro i _ ht
    exact normal h hreg (hm i) ht
  · intro F hF
    have hn := hf.count.trans hx.symm
    specialize eq (vector hn e F)
    unfold v b at eq
    rw [read_prices hn hF hf.targets] at eq
    rw [← eq]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun x => x * q i) (read_prices hn hF (hf.col _ (hm i))).symm

theorem has_scheme (h : Available e) : ∃ g n, Nonempty (Scheme g e n) := by
  obtain ⟨g,p,z,a,b,c⟩ := h
  exact ⟨g,make_scheme a b c⟩

end
end PairTest
