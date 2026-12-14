module
public import P.M64584

@[expose] public section

namespace w387988.w875162.w683573

open w351061

theorem w405809 : w755515 := by
  intro w003307 p _ Λ l Y S S' G G' c t s hp hΛ hY hG hG' ht w082701
  have w237077 : ∀ u : ℂ, ‖u‖ ≤ 1 / 4 → |u.im| ≤ Y + 1 := fun u hu =>
    (Complex.abs_im_le_norm u).trans (hu.trans (by linarith))
  unfold w257886 w233411
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h0 := w003307 p Λ 0 t (m 0) hp hΛ ht
  have h1 := w003307 p Λ 1 (t + s) (m 1) hp hΛ w082701
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [((hG.2.2 (m 0)).2 t (w237077 t ht)).2 h0,
    ((hG'.2.2 (m 1)).2 (t + s) (w237077 _ w082701)).2 h1]
  simp only [Fin.prod_univ_two, w873577, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end w387988.w875162.w683573
