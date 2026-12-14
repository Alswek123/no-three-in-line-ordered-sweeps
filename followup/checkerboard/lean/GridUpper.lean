import SampleCover

namespace Board.Grid
noncomputable section

def quoteLine (n : ℕ) (e : ℤ) (r : Fin 4) (P : ℝ → ℝ) (k : ℤ) :=
  let F := cut P (outer n)
  let x := (k:ℝ)+shift n e r
  if r.val < 2 then mean (mean F) x else mean F x

def charges (n : ℕ) (e : ℤ) (A B C D : ℝ → ℝ) (r : Fin 4) :=
  quoteLine n e r (if r=0 then A else if r=1 then B else if r=2 then C else D)

theorem quote_nonneg (n : ℕ) (e : ℤ) (r : Fin 4) (P : ℝ → ℝ) (k : ℤ) :
    0 ≤ quoteLine n e r P k := by
  unfold quoteLine
  dsimp only
  split
  · exact mean_nn (mean_nn (cut_nn _ _)) _
  · exact mean_nn (cut_nn _ _) _

theorem quote_covers (n : ℕ) (e : ℤ) {A B C D : ℝ → ℝ}
    (ha : ValidPrice A) (hb : ValidPrice B) (hc : ValidPrice C) (hd : ValidPrice D)
    (h : SquareCover A B C D) : GridCover n e (charges n e A B C D) := by
  refine ⟨fun r k => quote_nonneg _ _ _ _ _,?_⟩
  intro q
  obtain ⟨a,b,c,d⟩ := board_info q
  have cost := sample_cover ha hb hc hd h (outer_pos n) a b
  rw [← c,← d] at cost
  change 1 ≤ mean (mean (cut A (outer n))) ((q.val.1:ℝ)+ -center n) +
    mean (mean (cut B (outer n))) ((q.val.2:ℝ)+ -center n) +
    mean (cut C (outer n)) ((level e 2 q:ℝ)+shift n e 2) +
    mean (cut D (outer n)) ((level e 3 q:ℝ)+shift n e 3)
  exact cost

theorem axial_margin (n : ℕ) (e : ℤ) (r : Fin 4) (hr : r.val < 2)
    (k : ℤ) (hk : k ∈ levels n e r) :
    -outer n ≤ (k:ℝ)+shift n e r-1 ∧ (k:ℝ)+shift n e r+1 ≤ outer n := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨a,b,_,_⟩ := board_info (n:=n) (e:=e) ⟨q,hq⟩
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · exact a
  · exact b

theorem diag_margin (n : ℕ) (e : ℤ) (r : Fin 4) (hr : ¬r.val < 2)
    (k : ℤ) (hk : k ∈ levels n e r) :
    -outer n ≤ (k:ℝ)+shift n e r-1/2 ∧ (k:ℝ)+shift n e r+1/2 ≤ outer n := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨⟨a,b⟩,⟨c,d⟩,i,j⟩ := board_info (n:=n) (e:=e) ⟨q,hq⟩
  rcases (show r=2 ∨ r=3 by omega) with rfl|rfl
  · rw [i]
    constructor <;> linarith
  · rw [j]
    constructor <;> linarith

theorem quote_cost (n : ℕ) (e : ℤ) (r : Fin 4) {P : ℝ → ℝ} (hp : ValidPrice P) :
    (∑ k ∈ levels n e r, quoteLine n e r P k) ≤ outer n*toll P := by
  rw [← cut_cost hp (outer_pos n)]
  have lr : -outer n ≤ outer n := by linarith [outer_pos n]
  by_cases hr : r.val < 2
  · simp only [quoteLine,if_pos hr]
    exact cost_twice (cut_cont hp _) (cut_nn P _) _ _ lr (axial_margin n e r hr)
  simp only [quoteLine,if_neg hr]
  exact cost_once (cut_cont hp _) (cut_nn P _) _ _ lr (diag_margin n e r hr)

theorem upper_bill (r : Root) (n : ℕ) (e : ℤ) :
    ∃ p : Fin 4 → ℤ → ℝ, GridCover n e p ∧ invoice n e p ≤ ((n:ℝ)+1)*alpha r := by
  obtain ⟨P,Q,⟨hp,hq,pp,pq,h⟩,price⟩ := attain r
  have hP := expand_valid hp pp
  have hQ := expand_valid hq pq
  refine ⟨_,quote_covers n e hQ hQ hP hP (expand_cover h),?_⟩
  have sum : toll (expandFee Q) + toll (expandFee Q) + toll (expandFee P) +
      toll (expandFee P) = alpha r := by
    unfold expense at price
    linarith only [expand_cost hp,expand_cost hq,price]
  rw [invoice,Fin.sum_univ_four,← sum,show (n:ℝ)+1=2*outer n by unfold outer; ring]
  have aux := add_le_add (add_le_add (add_le_add (quote_cost n e 0 hQ) (quote_cost n e 1 hQ))
    (quote_cost n e 2 hP)) (quote_cost n e 3 hP)
  rw [mul_assoc]
  rw [← mul_add,← mul_add,← mul_add] at aux
  exact mul_le_mul_of_nonneg_left aux (by norm_num : (0:ℝ) ≤ 2)

#print axioms Board.Grid.upper_bill
end
end Board.Grid
