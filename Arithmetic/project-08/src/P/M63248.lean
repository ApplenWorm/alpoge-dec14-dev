module

public import P.M52356

@[expose] public section

noncomputable section

namespace w387988.w623502

open Polynomial w387988.w897473

private lemma w288718 {R : Type*} [CommRing R] (G : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private lemma w049544 {R : Type*} [CommRing R] (G : R[X][X]) (n : ℕ) :
    (Bivariate.swap G).natDegree ≤ n ↔ ∀ i, (G.coeff i).natDegree ≤ n := by
  simp only [natDegree_le_iff_coeff_eq_zero, Polynomial.ext_iff, w288718, coeff_zero]
  exact ⟨fun h i N hN => h N hN i, fun h N hN i => h i N hN⟩

theorem w039269 : w627488 := by
  intro K _ G
  refine ⟨fun n => ?_, Bivariate.swap_swap_apply G, fun h => h.map Bivariate.swap,
    fun x y => ?_⟩
  · rw [w049544]
    rfl
  · rw [← coe_aevalAeval_eq_evalEval, ← coe_aevalAeval_eq_evalEval, Bivariate.aevalAeval_swap]

end w387988.w623502
