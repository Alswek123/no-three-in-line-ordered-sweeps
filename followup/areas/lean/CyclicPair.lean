import CyclicIsolation

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


variable {I F K : Type*} [Field F] [Field K] [Fintype I] [Fintype F] [Fintype K]

def Separated (v : I → F × F) (w : I → K × K) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (v i) (v j) (v k) = 0 →
    det (w i) (w j) (w k) ≠ 0

omit [Fintype I] [Fintype F] [Fintype K] in
theorem Separated.symm {v : I → F × F} {w : I → K × K}
    (s : Separated v w) : Separated w v :=
  fun i j k ij ik jk e d => s i j k ij ik jk d e

omit [Fintype I] [Fintype F] in
theorem det_line {v : I → F × F} {i j k : I} {l : AffLine F}
    (hi : intercept l.1 (v i) = l.2) (hj : intercept l.1 (v j) = l.2)
    (hk : intercept l.1 (v k) = l.2) : det (v i) (v j) (v k) = 0 := by
  obtain ⟨_|m,b⟩ := l
  · simp only [intercept] at hi hj hk
    simp [det,hi,hj,hk]
  simp only [intercept] at hi hj hk
  unfold det
  linear_combination ((v j).1-(v i).1)*(hk-hi) - ((v k).1-(v i).1)*(hj-hi)

omit [Fintype F] in
theorem mem_aff {v : I → F × F} {l : AffLine F} {i : I} :
    i ∈ affThrough v l ↔ intercept l.1 (v i) = l.2 := by
  simp [affThrough]

omit [Fintype F] [Fintype K] in
theorem Separated.isolates {v : I → F × F} {w : I → K × K}
    (s : Separated v w) : Isolates v w := by
  intro i j ij eq
  obtain ⟨d,hd⟩ := shared_direction (w i) (w j)
  let l : AffLine K := (d,intercept d (w i))
  have hi : intercept l.1 (w i) = l.2 := rfl
  have hj : intercept l.1 (w j) = l.2 := hd.symm
  refine ⟨l,?_⟩
  ext k
  rw [mem_aff,mem_insert,mem_singleton]
  constructor
  · intro hk
    by_contra h
    obtain ⟨ki,kj⟩ := not_or.mp h
    exact s i j k ij (Ne.symm ki) (Ne.symm kj) (by simp [det,eq])
      (det_line (l:=l) (v:=w) (i:=i) (j:=j) (k:=k) hi hj hk)
  rintro (rfl|rfl) <;> assumption

theorem gain_pos (r : ℤ) (h : 5 ≤ r) : 0 < (r-1)*(r-2)-2*r := by
  nlinarith [sq_nonneg (r-5)]

theorem two_cancellations {p q x y : ℤ} (p5 : 5 ≤ p) (pq : p < q)
    (xx : 0 ≤ x) (yy : 0 ≤ y)
    (h : (p-1)*(p-2)*x ≤ 2*(p*q*(q-p)+q*y))
    (k : (q-1)*(q-2)*y ≤ 2*(q*p*(p-q)+p*x)) : False := by
  have a := gain_pos p p5
  have b := gain_pos q (by omega)
  have e := mul_nonneg b.le yy
  have hx : x = 0 := by
    by_contra hn
    have t := mul_pos a (lt_of_le_of_ne xx (Ne.symm hn))
    linarith
  have d := mul_pos (mul_pos (show 0 < q by omega) (show 0 < p by omega)) (sub_pos.mpr pq)
  have m := mul_nonneg (show 0 ≤ (q-1)*(q-2) by omega) yy
  rw [hx] at k
  linarith

theorem separated_false {v : I → F × F} {w : I → K × K}
    (s : Separated v w)
    (size : Fintype.card I = Fintype.card F * Fintype.card K)
    (p5 : 5 ≤ Fintype.card F) (pq : Fintype.card F < Fintype.card K) : False := by
  have H := isolation_bound s.isolates (Fintype.card F)
    (by rw [size];push_cast;rfl)
  have G := isolation_bound s.symm.isolates (Fintype.card K)
    (by rw [size];push_cast;ring)
  exact two_cancellations (p:=Fintype.card F) (q:=Fintype.card K)
    (by omega) (by omega) (coll_nonneg v) (coll_nonneg w) H G

end CyclicTriples
