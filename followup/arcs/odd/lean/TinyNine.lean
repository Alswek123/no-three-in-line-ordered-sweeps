import TinyNineSum

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}

omit [Fintype F] in
theorem Solo.separate {a r : PG F} (h : Solo S l p) (g : Solo S a r) (n : l ≠ a) : p ≠ r :=
  fun e => h.elsewhere g.2.1.ge n (e.symm ▸ g.inc)

theorem no_nine (ht : (2:F) ≠ 0) (h : PairClean S) (hq : Fintype.card F = 9)
    {r d a c : PG F} (lr : l ≠ r) (ld : l ≠ d) (rd : r ≠ d)
    (hp : Solo S l p) (hx : Solo S l x) (hy : y ∈ pts S l)
    (ha : Solo S r a) (hc : Solo S r c) (hy' : y ∈ pts S r)
    (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y)
    (ac : a ≠ c) (ay : a ≠ y) (cy : c ≠ y)
    (four : multiplicity S d = 4) (dy : ¬Inc d y) : False := by
  obtain ⟨N⟩ := h.normal
  obtain ⟨m,b,q⟩ := N.placed hp.2.1.ge
  obtain ⟨n,o,w⟩ := N.placed ha.2.1.ge
  have big : 3 ≤ multiplicity S d := by omega
  obtain ⟨t,z,u⟩ := N.placed big
  obtain ⟨i,pi,ei⟩ := N.coords q hp.1
  obtain ⟨j,xj,ej⟩ := N.coords q hx.1
  obtain ⟨k,yk,ek⟩ := N.coords q hy
  obtain ⟨g,ag,eg⟩ := N.coords w ha.1
  obtain ⟨v,cv,ev⟩ := N.coords w hc.1
  have amp := mid_row ei ej ek (N.mid q hp hx hy pi xj yk px py xy) t
  have amp' := mid_row eg ev ((N.incidence w yk).mp (pts_mem.mp hy').2)
    (N.mid w ha hc hy' ag cv yk ac ay cy) t
  have sz : (column N.f t z).card = 4 := by
    have e := N.T.multi S (line t z)
    rw [N.eq,u.1,four,graph_mult,if_neg (Ne.symm u.2),add_zero] at e
    exact e
  exact nine_sum ht hq N.perm sz
    (N.diff pi xj px) (N.diff pi ag (hp.separate ha lr)) (N.diff pi cv (hp.separate hc lr))
    (N.diff pi yk py) (N.diff xj ag (hx.separate ha lr)) (N.diff xj cv (hx.separate hc lr))
    (N.diff xj yk xy) (N.diff ag cv ac) (N.diff ag yk ay) (N.diff cv yk cy)
    (mt (N.incidence u pi).mpr (hp.elsewhere big ld))
    (mt (N.incidence u xj).mpr (hx.elsewhere big ld))
    (mt (N.incidence u ag).mpr (ha.elsewhere big rd))
    (mt (N.incidence u cv).mpr (hc.elsewhere big rd))
    (mt (N.incidence u yk).mpr dy) amp amp'

end Small

end OddSecants
