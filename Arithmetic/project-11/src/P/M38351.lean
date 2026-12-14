import P.M74642

namespace w403962.w233010.w854193
open w439130

theorem w014220 : w754598 := by
  intro w654594 par cert w222559 B hB j hj
  obtain ⟨w938749, hunit, hsize, w535351⟩ := par j hj
  have w578199 : 1 ≤ depth j := Nat.one_le_two_pow
  have hT : (0 : ℝ) < 20 * (v791575 j : ℝ) / Real.log 2 := by
    have : (1000 : ℝ) ≤ v791575 j := by exact_mod_cast hunit
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have w632393 : w838412 (v776834 j) (depth j) (w179566 j) (w649828 j)
      (w846084.w858573 2 (depth j) (w649828 j)) :=
    cert _ _ _ (5 * v791575 j) _ _ hT w578199 (by omega) (by unfold w649828; omega)
      (w654594 (w100910 j) (v791575 j) hunit)
  have w560534 := hB (w937576 (v776834 j)) (Fin 3) (w877358 (v776834 j)) (depth j + 1) 2
    (3 * v776834 j + 5) (size j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hsize (by omega) w535351 (by omega)
  refine w222559 j (v776834 j) (depth j) (w179566 j) (w649828 j) _ (size j) _ (by omega)
    (by unfold v776834; omega) w578199 (by unfold w649828; omega) w938749 le_rfl
    (by unfold w710886; omega) w632393 ?_
  exact v285448.mono w560534 (by unfold w710886; omega) (by unfold w710886; omega)

end w403962.w233010.w854193
