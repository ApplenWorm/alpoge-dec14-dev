module
public import P.M09764

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module

theorem w074254 : w122540 := by
  intro G G' w513829 g F E _ _ _ _ V hV
  obtain ⟨inst, hm, c, hc, w463900⟩ := w122540.w861912 (F := F) V hV
  obtain ⟨hg, w763151, hT⟩ := w122540.w169921 w513829 (n := finrank ℚ F) hm hc
  refine ⟨inst, hm.trans hg, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ F] at w463900
  have hDF : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  calc _ ≤ _ := w463900
    _ ≤ G' (g + finrank ℚ F) + G' (g + finrank ℚ F) * Real.log |(discr F : ℝ)| :=
        add_le_add (by exact_mod_cast hT) (mul_le_mul_of_nonneg_right (by exact_mod_cast w763151) hDF)
    _ = _ := by ring

end w387988.w430892
