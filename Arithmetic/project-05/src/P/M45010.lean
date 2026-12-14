import P.M37230

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField
open w357961.w560388.w574028 (ex)

namespace w796095

theorem w486825 {S : Type} [CommRing S] {r : ℕ} (z : w667447 r → S) (G : MvPolynomial (Fin 2) S) :
    eval z (w011551 S r G) = w009707 G (z w667447.w136368) (z w667447.v198511) := by
  have h : w011551 S r G = rename ![w667447.w136368, w667447.v198511] G := by
    rw [w011551, rename_eq_aeval]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h, eval_rename, w009707]
  congr 2
  funext i
  fin_cases i <;> rfl

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem w085888 (R : w826054 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.w223371 G K') (w737894 (𝓞 F) r) = ∏ j, R.part j ^ ex r j := by
  simp [w737894, map_prod, w826054.w223371]

theorem w198738 (R : w826054 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.w223371 G K') (w314870 (𝓞 F) r) = R.w464261 := by
  simp [w314870, map_prod, w826054.w223371, w826054.w464261]

theorem w381410 (R : w826054 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.w223371 G K') (w011551 (𝓞 F) r (R.v489398 G)) = R.v080867 G := by
  rw [w486825]
  rfl

end w796095

open w796095 in
theorem w169983 : w796095 := by
  intro F _ _ q r K' G B a b R hR i
  have w573381 := w381410 R G K'
  have hp := w085888 R G K'
  have hg := w198738 R G K'
  match i with
  | 0 =>
    simp only [v748800, Matrix.cons_val_zero, map_sub, map_mul, map_pow, eval_C, eval_X, w573381]
    simp only [w826054.w223371, Sum.elim_inl, Matrix.cons_val]
    rw [← hR.w305471]
    ring
  | 1 =>
    simp only [v748800, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, eval_C, eval_X, w573381, hp]
    simp only [w826054.w223371, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.split
  | 2 =>
    simp only [v748800, Matrix.cons_val, map_sub, map_mul, eval_C, eval_X]
    simp only [w826054.w223371, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.w305471
  | 3 =>
    simp only [v748800, Matrix.cons_val, map_sub, map_mul, map_pow, eval_X, hg]
    simp only [w826054.w223371, Sum.elim_inl, Matrix.cons_val, sub_self]
  | 4 =>
    simp only [v748800, Matrix.cons_val, map_sub, map_add, map_mul, eval_C, eval_X]
    simp only [w826054.w223371, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.w096180

end w439130.w000119
