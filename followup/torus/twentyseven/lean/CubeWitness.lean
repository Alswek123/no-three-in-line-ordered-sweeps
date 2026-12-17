import TorBasic

/-!
A sufficient test for a finite witness. This is purely an exclusion
test. We do not assert sufficiency of a divisibility test for collinearity.
-/
open TorusSix
namespace Cube27
variable {n : ℤ} {p q r : Pt}

def det (p q r : Pt) : ℤ :=
  (q.1-p.1)*(r.2-p.2) - (r.1-p.1)*(q.2-p.2)

def modulus (n : ℤ) (p q r : Pt) : ℤ :=
  if 3 ∣ q.1-p.1 ∧ 3 ∣ r.1-p.1 ∧ 3 ∣ q.2-p.2 ∧ 3 ∣ r.2-p.2 ∧ 3 ∣ n then 3*n else n

lemma necessary (h : Line n n p q r) : modulus n p q r ∣ det p q r := by
  obtain ⟨a,b,⟨u,hx,hy⟩,v,kx,ky⟩ := h
  obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp hx
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp kx
  obtain ⟨l,hl⟩ := Int.modEq_iff_dvd.mp hy
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp ky
  have hdet : det p q r = n*((r.2-p.2)*s-(q.2-p.2)*t+(q.1-p.1)*j-(r.1-p.1)*l+n*(t*l-s*j)) := by
    unfold det
    linear_combination (r.2-p.2-n*j)*hs - (q.2-p.2-n*l)*ht + (a*u)*hj - (a*v)*hl
  rw [hdet]
  unfold modulus
  split
  · rename_i h
    rw [mul_comm 3]
    exact mul_dvd_mul (dvd_refl _) (dvd_add (dvd_sub (dvd_add (dvd_sub
      (dvd_mul_of_dvd_left h.2.2.2.1 _) (dvd_mul_of_dvd_left h.2.2.1 _))
      (dvd_mul_of_dvd_left h.1 _)) (dvd_mul_of_dvd_left h.2.1 _)) (dvd_mul_of_dvd_left h.2.2.2.2 _))
  · exact dvd_mul_right _ _

def test (n : ℤ) (p q r : Pt) : Bool := decide (¬ modulus n p q r ∣ det p q r)

def pairs (n : ℤ) (p : Pt) : List Pt → Bool
  | [] => true
  | q::L => L.all (test n p q) && pairs n p L

def triples (n : ℤ) : List Pt → Bool
  | [] => true
  | p::L => pairs n p L && triples n L

lemma pairs_ok {L : List Pt} (h : pairs n p L = true)
    (hq : q ∈ L) (hr : r ∈ L) (hne : q ≠ r) : ¬ Line n n p q r := by
  induction L with
  | nil => simp at hq
  | cons z L ih =>
    simp only [pairs,Bool.and_eq_true,List.all_eq_true,test,decide_eq_true_eq] at h
    intro hc
    rcases List.mem_cons.mp hq with hq'|hq' <;> rcases List.mem_cons.mp hr with hr'|hr'
    · exact hne (hq'.trans hr'.symm)
    · subst z
      exact h.1 r hr' (necessary hc)
    · subst z
      exact h.1 q hq' (necessary hc.swap)
    · exact ih h.2 hq' hr' hc

lemma triples_ok {L : List Pt} (h : triples n L = true) : Cap n n L.toFinset := by
  induction L with
  | nil => simp [Cap]
  | cons z L ih =>
    simp only [triples,Bool.and_eq_true] at h
    intro a ha b hb c hc ab ac bc e
    simp only [List.mem_toFinset,List.mem_cons] at ha hb hc
    by_cases za : a = z
    · subst z
      exact pairs_ok h.1 (hb.resolve_left ab.symm) (hc.resolve_left ac.symm) bc e
    by_cases zb : b = z
    · subst z
      exact pairs_ok h.1 (ha.resolve_left za) (hc.resolve_left bc.symm) ac e.flip
    have ha' := ha.resolve_left za
    have hb' := hb.resolve_left zb
    rcases hc with rfl|hc
    · exact pairs_ok h.1 ha' hb' ab e.swap.flip
    · exact ih h.2 a (List.mem_toFinset.mpr ha') b (List.mem_toFinset.mpr hb')
        c (List.mem_toFinset.mpr hc) ab ac bc e

def good (n : ℤ) (L : List Pt) : Bool :=
  L.all fun p => decide (0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n)

def Has (n : ℤ) (v : ℕ) : Prop :=
  ∃ S, Valid n n S ∧ Cap n n S ∧ S.card = v

lemma build {L : List Pt} {v : ℕ} (hn : L.Nodup) (hc : L.length = v)
    (hg : good n L = true) (ht : triples n L = true) : Has n v := by
  refine ⟨L.toFinset,?_,triples_ok ht,(List.toFinset_card_of_nodup hn).trans hc⟩
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp hg a (List.mem_toFinset.mp ha))

def example20 : List Pt := [(13,12),(9,2),(7,17),(0,7),(26,12),(4,0),(15,25),(20,7),(12,15),(15,4),(1,25),(20,5),(17,19),(10,9),(13,11),(9,9),(3,17),(2,0),(4,22),(26,5)]

set_option maxHeartbeats 5000000 in
theorem attained : Has 27 20 := by
  apply build (L := example20) <;> decide

end Cube27
