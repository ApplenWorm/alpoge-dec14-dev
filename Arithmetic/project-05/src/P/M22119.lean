module
public import P.M04038
public import P.M51987

@[expose] public section

noncomputable section
namespace w439130.w056610.w794688
open w351061 MvPolynomial w439130.V w439130.V.w618655

theorem w740681 (P : Pair) (b : Fin (P.M + 1)) :
    IntermediateField.adjoin ℚ (Set.range fun i => P.x i / P.x b) = ⊤ := by
  refine eq_top_iff.2 (P.w501751 ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨i, rfl⟩
  have hxi : P.x i = (P.x i / P.x b) / (P.x 0 / P.x b) := by
    rw [P.x_zero]; field_simp [P.x_ne b]
  rw [hxi]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    (IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩)

theorem w147141 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hb : ∀ i, P.x i / P.x b ∈ O) : ∃ (S : Fin P.n → Fin (P.M + 1)) (e : Fin P.n → Bool),
      P.w965591 (fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b) ≠ 0 ∧
        ∀ l, O.valuation (if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b) = 1 := by
  set y : Fin (P.M + 1) → P.K := fun i => P.x i / P.x b with hy
  obtain ⟨S, hS⟩ := w475537 P y (w740681 P b)
  set w : Fin P.n → P.K := fun l => P.x (S l) / P.x b with hw
  have hw0 : ∀ l, w l ≠ 0 := fun l => div_ne_zero (P.x_ne _) (P.x_ne b)
  have w500811 : ∀ l, O.valuation (w l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (hb _)
  refine ⟨S, fun l => decide (O.valuation (w l) ≠ 1), ?_, ?_⟩
  · set v : Fin P.n → P.K := fun l =>
      if decide (O.valuation (w l) ≠ 1) then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b with w573381
    have w961853 : ∀ l, v l ≠ 0 := by
      intro l
      simp only [w573381]
      split_ifs with h
      · intro h0
        have h1 := Valuation.map_one_add_of_lt O.valuation
          (lt_of_le_of_ne (w500811 l) (of_decide_eq_true h))
        rw [h0, map_zero] at h1
        exact zero_ne_one h1
      · exact hw0 l
    have w197245 : ∀ l j, P.w107538 j (v l) = P.w107538 j (w l) := by
      intro l j
      simp only [w573381, hw]
      split_ifs
      · rw [map_add, Derivation.map_one_eq_zero, zero_add]
      · rfl
    have w841431 : (Matrix.of fun i j => P.w107538 j (v i) / v i) =
        Matrix.diagonal (fun l => w l / v l) * Matrix.of fun i j => P.w107538 j (w i) / w i := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, w197245]
      field_simp [w961853 i, hw0 i]
    have w463900 : P.w965591 v = (∏ l, w l / v l) * P.w965591 w := by
      simp only [Pair.w965591]
      rw [w841431, Matrix.det_mul, Matrix.det_diagonal]
    rw [w463900]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => div_ne_zero (hw0 l) (w961853 l))
      (w344907 P hS)
  · intro l
    by_cases h : O.valuation (w l) = 1
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      exact h
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true]
      exact Valuation.map_one_add_of_lt O.valuation (lt_of_le_of_ne (w500811 l) h)

end w439130.w056610.w794688
