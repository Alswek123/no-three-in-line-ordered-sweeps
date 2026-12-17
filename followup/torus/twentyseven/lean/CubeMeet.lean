import CubeBlock

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

variable {m : ℕ} {c s δ : F}

theorem two_on_ray (h : Cap 27 27 S) (hp : p ∈ beam S d a t y)
    (hq : q ∈ beam S d a t y) (hr : r ∈ beam S d a t y)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (e : L d t k p = L d t k q) (f : L d t k p = L d t k r) : False := by
  have g : 3 ≤ (ray S d a t y k (L d t k p)).card :=
    triple (sure hp) (in_box.mpr ⟨hq,e.symm⟩) (in_box.mpr ⟨hr,f.symm⟩) pq pr qr
  have lim := thin h d a t y k (L d t k p)
  omega

theorem meet_last (d : J) (t : F) (e : u d (base p) ≠ u d (base q)) :
    ∃ k, L d t k p = L d t k q := by
  refine ⟨(W d t p - W d t q)/(u d (base p)-u d (base q)),?_⟩
  simp only [L]
  linear_combination -(div_mul_cancel₀ (W d t p - W d t q) (sub_ne_zero.mpr e))

theorem beam_triple (h : Cap 27 27 S) (hp : p ∈ beam S d a t y)
    (hq : q ∈ beam S d a t y) (hr : r ∈ beam S d a t y)
    (pq : u d (base p) ≠ u d (base q)) (pr : u d (base p) ≠ u d (base r))
    (qr : u d (base q) ≠ u d (base r)) :
    W d t p + W d t q + W d t r ≠ 0 := by
  intro v
  obtain ⟨k,e⟩ := meet_last d t pq
  have g := apart _ _ _ pq pr qr
  have w : L d t k p + L d t k q + L d t k r = 0 := by
    unfold L
    linear_combination v-k*g
  have f : L d t k p = L d t k r := by linear_combination (norm := fring) -w-e
  exact two_on_ray h hp hq hr (ne_of_apply_ne (fun z => u d (base z)) pq)
    (ne_of_apply_ne (fun z => u d (base z)) pr) (ne_of_apply_ne (fun z => u d (base z)) qr) e f

theorem beam_four_eq {w : Pt} (h : Cap 27 27 S) (hp : p ∈ beam S d a t y)
    (hq : q ∈ beam S d a t y) (hr : r ∈ beam S d a t y) (hw : w ∈ beam S d a t y)
    (pq : p ≠ q) (e : u d (base p) = u d (base q))
    (pr : u d (base p) ≠ u d (base r)) (pw : u d (base p) ≠ u d (base w))
    (rw' : u d (base r) ≠ u d (base w)) :
    W d t p + W d t q = W d t r + W d t w := by
  have pe := beam_triple h hp hr hw pr pw rw'
  have qr : u d (base q) ≠ u d (base r) := e ▸ pr
  have qw : u d (base q) ≠ u d (base w) := e ▸ pw
  have qe := beam_triple h hq hr hw qr qw rw'
  have ne : W d t p ≠ W d t q := by
    intro we
    obtain ⟨k,f⟩ := meet_last d t pr
    have l : L d t k p = L d t k q := by simp only [L,e,we]
    exact two_on_ray h hp hq hr pq (ne_of_apply_ne (fun z => u d (base z)) pr)
      (ne_of_apply_ne (fun z => u d (base z)) qr) l f
  have v : ∀ i j k : F, i ≠ j → i+k ≠ 0 → j+k ≠ 0 → i+j=k := by decide
  exact v _ _ _ ne (by rwa [← add_assoc]) (by rwa [← add_assoc])

def PairAt (A : Block S c δ) (s t : F) : Prop :=
  W (some s) t (A.p (A.plus s)) = W (some s) t (A.p (A.minus s))

namespace Block
variable (A : Block S c δ)

theorem plus_site (s : F) : A.p (A.plus s) ∈ site S (some s) (c,δ) (A.dblZ s) :=
  in_box.mpr ⟨A.mem _,A.plus_z s⟩
theorem minus_site (s : F) : A.p (A.minus s) ∈ site S (some s) (c,δ) (A.dblZ s) :=
  in_box.mpr ⟨A.mem _,A.minus_z s⟩
theorem doubled (s : F) : 2 ≤ (site S (some s) (c,δ) (A.dblZ s)).card :=
  dbl (A.plus_site s) (A.minus_site s) (A.both s)
theorem pair_at (s : F) : ∃ t, PairAt A s t := by
  apply meet (A.plus_site s) (A.minus_site s)
  intro e
  have v : B (A.p (A.plus s)).2 = B (A.p (A.minus s)).2 := congrArg Prod.snd e
  rw [A.digit,A.digit] at v
  exact A.both s (congrArg _ v)

theorem no_repeat (h : Cap 27 27 S) (g : PairAt A s t)
    (hp : p ∈ S) (hz : z (some s) (base p) = z (some s) (c,δ))
    (ne : (p.2:F) ≠ δ) :
    B (Z (some s) p) ≠ A.dblZ s + t * ((p.2:F)-δ) := by
  intro e
  have l := match_stop h (A.plus_site s) (A.minus_site s) (A.both s) g
  have f : p ∈ away S (some s) (A.p (A.plus s)) t := by
    refine in_box.mpr ⟨in_rest.mpr ⟨hp,?_,?_⟩,?_⟩
    · rw [A.base_p];exact hz
    · rw [A.base_p]
      exact ne_of_apply_ne Prod.snd ne
    · rw [T,T,e,A.plus_z,A.base_p]
      simp only [u,base]
      ring
  have k := card_pos.mpr ⟨_,f⟩
  omega

theorem miss (h : Cap 27 27 S) (g : PairAt A s t) {d v : F} (B' : Block S d v)
    (zv : z (some s) (d,v) = z (some s) (c,δ)) (ne : v ≠ δ) :
    A.dblZ s + t * (v-δ) = B'.dblZ s + B'.a := by
  have m (y : F) : B (Z (some s) (B'.p y)) ≠ A.dblZ s + t * (v-δ) := by
    have e : ((B'.p y).2 : F) = v := congrArg Prod.snd (B'.base_p y)
    have j := A.no_repeat h g (B'.inS y) (by rw [B'.base_p];exact zv) (by rw [e];exact ne)
    rwa [e] at j
  have w := m (B'.plus s)
  have v₀ := m (B'.middle s)
  rw [B'.plus_z] at w
  rw [B'.centre] at v₀
  have rule : ∀ a b c : F, a ≠ 0 → b ≠ c → b-a ≠ c → c = b+a := by decide
  exact rule _ _ _ B'.nz w v₀

end Block

end Cube27
