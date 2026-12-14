module
public import P.M73293

@[expose] public section

namespace w387988

open NumberField Height Module w351061

theorem w269621 : w602345 := by
  intro F _ _ x y
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast Module.finrank_pos
  have hsub := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at hsub
  calc ht (x - y)
    _ ≤ (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F := by
        unfold ht; gcongr
    _ = ht x + ht y + Real.log 2 := by
        unfold ht; field_simp; ring

end w387988
