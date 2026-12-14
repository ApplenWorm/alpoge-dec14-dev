import P.M27980

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w357961.w904492 w903466 w357961.v747052.Sub

theorem w796869 : w171972 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := w837720 ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, w837720, Matrix.det_fin_two]
  have pt : w110438 g = ((s : ℚ), 1) := by simp [hg, w837720, w110438]
  have idx : E.v498322 ((E.w492462 : ℝ) - j) = j + 1 := by
    rw [v999155.v498322, show ((E.w492462 : ℝ) - j : ℝ) =
        ((E.w492462 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have w324956 := v522024.w854636 E.tov999155 hk det (pt ▸ hs) ((E.w492462 : ℝ) - j) (j + 1)
  rw [pt, E.w775319 hs, show E.v565840.step ((E.w492462 : ℝ) - j) =
      E.w629235 (j + 1) from congrArg E.w629235 idx] at w324956
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.w915440 (j + 1)).v663963 (w741098 g (j + 1)) ≤ (E.w629235 (j + 1)).w324956 g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, v747052.Sub.v117787]; exact v698166 _ (E.w194391 le_rfl))
  have unit := (w879700 det (j + 1)).isUnit
  rw [w373349, w668174.w479388, ← hg]
  have back : E.w915440 (j + 1) = ((E.w915440 (j + 1)).v663963 (w741098 g (j + 1))).map
      (w741098 g (j + 1)) := by
    rw [w922803 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), v915491,
      Matrix.mul_nonsing_inv _ unit, w814341]
  refine back.le.trans (v146988 _ ((low.trans w324956).trans (w096462 fun i => w560912.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end w439130.E.v307400
