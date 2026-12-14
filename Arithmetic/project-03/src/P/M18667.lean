module
public import P.M35475

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w781877 {A : ℕ → ℕ → ℕ → ℕ} {w809109 : ℕ → ℕ} (w181890 : w864747 A) (w285542 : w059143 w809109)
    (w647901 : w642778) (w833363 : w009082) (w914168 : w914129) (hB : w895455) :
    w955737 (w710467 A w809109) := by
  intro n e d K _ _ hd α P hnd w795580 k hsum hsome
  obtain ⟨hα0, w432456⟩ := hnd
  have hc : (fun l => (P l).eval (k : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome; intro h; exact hi (congrFun h i)
  obtain ⟨i, j, hij, _, _, w036682⟩ := w181890 K d hd n (fun l => (P l).eval (k : K)) α k hα0 hc hsum
  have w190203 : α i / α j ≠ 0 := div_ne_zero (hα0 i) (hα0 j)
  have w800715 := w285542 K d hd (α i / α j) w190203 (w432456 i j hij)
  have w532320 : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
  have w794563 : |(k : ℝ)| ≤ (w809109 d : ℝ) * (|(k : ℝ)| * w819823 ![α i / α j]) := by
    have := mul_le_mul_of_nonneg_left w800715 w532320
    linarith
  obtain ⟨w671926, hAD⟩ := hB.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [w802410] at hAD; linarith
  have hP0 : ∀ l, 0 ≤ w819823 (fun j : Fin (e + 1) => (P l).coeff j) := fun l => (hB.1 K _ _).1
  set w528174 : ℝ := Real.log (|(k : ℝ)| + 1) with w862522
  have w418980 : 0 ≤ w528174 := Real.log_nonneg (by linarith)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w480414 : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity); linarith
  have w220495 : ∀ l, w819823 ![(P l).eval (k : K)] + w819823 ![α l] ≤
      w819823 (fun j : Fin (e + 1) => (P l).coeff j) + w819823 α + e * w528174 + e := by
    intro l
    have h1 := w647901 K e (P l) (w795580 l) k
    have h2 := w833363 K n α l
    linarith
  have w325597 : ∑ l, (w819823 ![(P l).eval (k : K)] + w819823 ![α l]) ≤
      w561748 e α P + n * w819823 α + n * e * w528174 + n * e := by
    calc ∑ l, (w819823 ![(P l).eval (k : K)] + w819823 ![α l])
        ≤ ∑ l : Fin n, (w819823 (fun j : Fin (e + 1) => (P l).coeff j) + w819823 α + e * w528174 + e) :=
          Finset.sum_le_sum fun l _ => w220495 l
      _ = (∑ l : Fin n, w819823 (fun j : Fin (e + 1) => (P l).coeff j)) + n * (w819823 α + e * w528174 + e) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ w561748 e α P + n * w819823 α + n * e * w528174 + n * e := by simp only [w561748]; nlinarith
  set X : ℝ := 1 + w561748 e α P + Real.log |(discr K : ℝ)| with hX
  have w057163 : 0 ≤ w561748 e α P := by
    simp only [w561748]; exact add_nonneg w671926 (Finset.sum_nonneg fun l _ => hP0 l)
  have hX1 : 1 ≤ X := by linarith
  set c2 : ℝ := 2 * ((n : ℝ) ^ 2 + 2) with w009678
  have w589096 : 0 ≤ c2 := by positivity
  set am : ℝ := (w181555 A n d : ℝ) with ham
  have w674454 : 0 ≤ am := Nat.cast_nonneg _
  set C1 : ℝ := c2 * (n + 1 + n * e) + am with w821773
  set w171972 : ℝ := c2 * n * e with w221389
  have w582607 : 0 ≤ w171972 := by positivity
  have w399405 : w819823 α ≤ w561748 e α P := by
    simp only [w561748]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hP0 l; linarith
  have hbound : |(k : ℝ)| * w819823 ![α i / α j] ≤ C1 * X + w171972 * w528174 := by
    refine w036682.trans ?_
    have h1 : c2 * ∑ l, (w819823 ![(P l).eval (k : K)] + w819823 ![α l]) ≤
        c2 * (w561748 e α P + n * w819823 α + n * e * w528174 + n * e) := mul_le_mul_of_nonneg_left w325597 w589096
    have h2 : (n : ℝ) * w819823 α ≤ n * X := mul_le_mul_of_nonneg_left (by linarith) w143865
    have h3 : (n : ℝ) * e ≤ n * e * X := le_mul_of_one_le_right (by positivity) hX1
    have h4 : w561748 e α P + n * w819823 α + n * e ≤ (1 + n + n * e) * X := by linarith
    have h5 : c2 * (w561748 e α P + n * w819823 α + n * e) ≤ c2 * ((1 + n + n * e) * X) :=
      mul_le_mul_of_nonneg_left h4 w589096
    have w911673 : am * (1 + Real.log |(discr K : ℝ)|) ≤ am * X := mul_le_mul_of_nonneg_left (by linarith) w674454
    have e1 : c2 * (w561748 e α P + n * w819823 α + n * e * w528174 + n * e) =
        c2 * (w561748 e α P + n * w819823 α + n * e) + c2 * n * e * w528174 := by ring
    have e2 : C1 * X + w171972 * w528174 = c2 * ((1 + n + n * e) * X) + am * X + c2 * n * e * w528174 := by
      rw [w821773, w221389]; ring
    rw [e2]
    linarith
  have w375447 : (0 : ℝ) ≤ w809109 d := Nat.cast_nonneg _
  have hfin : |(k : ℝ)| ≤ (w809109 d : ℝ) * C1 * X + ((w809109 d : ℝ) * w171972) * w528174 := by
    have := mul_le_mul_of_nonneg_left hbound w375447
    have w694113 : (w809109 d : ℝ) * (C1 * X + w171972 * w528174) = (w809109 d : ℝ) * C1 * X + ((w809109 d : ℝ) * w171972) * w528174 := by ring
    linarith
  have habs := w914168 |(k : ℝ)| ((w809109 d : ℝ) * C1 * X) ((w809109 d : ℝ) * w171972) w532320 (by positivity) hfin
  have hcast : (w710467 A w809109 n e d : ℝ) = 2 * (w809109 d : ℝ) * C1 + ((w809109 d : ℝ) * w171972) ^ 2 := by
    simp only [w710467, w821773, w221389, w009678, ham]; push_cast; ring
  rw [hcast]
  have hsq : ((w809109 d : ℝ) * w171972) ^ 2 ≤ ((w809109 d : ℝ) * w171972) ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
  have w033666 : (2 * (w809109 d : ℝ) * C1 + ((w809109 d : ℝ) * w171972) ^ 2) * X =
      2 * ((w809109 d : ℝ) * C1 * X) + ((w809109 d : ℝ) * w171972) ^ 2 * X := by ring
  rw [w033666]
  linarith

end w439130.v447140.v804606
