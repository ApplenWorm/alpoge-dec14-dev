import P.M12227

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w439130.w906888 w439130.w906888.w682013

namespace w986043

theorem w858472 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    w837720 K (w179921 ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [w179921, Matrix.one_apply, eq_comm]

theorem w587367 (m : ℕ) : m * Real.log 2 ≤ w894435 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [w894435]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end w986043

open w986043 in
theorem w484033 : w986043 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := w982506.v076777 (w837720 A.F t) Λ
  have hX : A.B.tow058570.v968609 X :=
    v747052.v968609.inf (v747052.v968609.w530411 (v747052.v968609.top ι) hΛ) (v747052.v968609.comap _ (v747052.v968609.bot κ))
  have cut := A.dg.cut X hX
  have w428092 : X.map (w837720 A.F (w179921 ι κ)) = Λ.v663963 (w837720 A.F t) := by
    rw [w858472]; exact w982506.w718283 _ _
  have hbot : A.dg.deg (X.v663963 (w837720 A.F (w788089 ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (v747052.v968609.comap _ hX)
  have w240723 : 0 ≤ A.B.v918804 (w179921 ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have w575453 := w587367 (Fintype.card ι + Fintype.card κ)
  rw [w428092, Fintype.card_sum] at cut
  push_cast at w575453 cut
  linarith

end w439130.w906888.v602443.w514021
