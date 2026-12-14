module
public import P.M81398

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem w101095 {k : Type*} [Field k] {F₁ E₁ F₂ E₂ : k[X]} {n₁ n₂ e : ℕ}
    (hF₁ : F₁.Monic) (w921786 : F₁.natDegree = 2 * n₁ + 1) (w371426 : E₁.Monic)
    (w176275 : E₁.natDegree = 2 * n₁) (hF₂ : F₂.Monic) (w795717 : F₂.natDegree = 2 * n₂ + 1)
    (w463963 : E₂.Monic) (w988757 : E₂.natDegree = 2 * n₂) {l m : k} (S : Finset k)
    (hS : e * (2 * n₁ + 2 * n₂ + 1) < S.card)
    (w107972 : ∀ x ∈ S, l * F₁.eval x ^ e * E₂.eval x ^ e = m * F₂.eval x ^ e * E₁.eval x ^ e) :
    l = m ∧ C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
  have hP : (F₁ ^ e * E₂ ^ e).Monic := (hF₁.pow e).mul (w463963.pow e)
  have hQ : (F₂ ^ e * E₁ ^ e).Monic := (hF₂.pow e).mul (w371426.pow e)
  have w513159 : (F₁ ^ e * E₂ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₁.pow e).natDegree_mul (w463963.pow e), natDegree_pow, natDegree_pow, w921786, w988757]
    ring
  have w308868 : (F₂ ^ e * E₁ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₂.pow e).natDegree_mul (w371426.pow e), natDegree_pow, natDegree_pow, w795717, w176275]
    ring
  have w759487 : C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ S (fun x hx => ?_) ?_
    · simpa only [eval_mul, eval_pow, eval_C] using w107972 x hx
    · rw [mul_assoc, mul_assoc]
      exact max_lt ((natDegree_C_mul_le _ _).trans_lt (w513159 ▸ hS))
        ((natDegree_C_mul_le _ _).trans_lt (w308868 ▸ hS))
  refine ⟨?_, w759487⟩
  have hc : (C l * (F₁ ^ e * E₂ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) =
      (C m * (F₂ ^ e * E₁ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) := by
    rw [← mul_assoc, ← mul_assoc, w759487]
  rw [coeff_C_mul, coeff_C_mul, ← w513159, hP.coeff_natDegree, w513159, ← w308868, hQ.coeff_natDegree,
    mul_one, mul_one] at hc
  exact hc

end w387988.v622112
